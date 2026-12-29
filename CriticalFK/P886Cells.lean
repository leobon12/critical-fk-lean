import CriticalFK.P536Events
import CriticalFK.P591Reading
import CriticalFK.P963
import CriticalFK.P962Marks
import CriticalFK.P564FanTree

/-! P886: the refined cells of a block are compact sets of the finite map which are read through a
countable Borel code; so the places of the refined pieces are Borel in the sample and the marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P886
open I01 P564

/-! Parts of the pieces. -/

theorem part_compact {x : PalmSample} (p : MosaicPiece x) (s t : ℚ) : IsCompact (p.part s t) := by
  unfold MosaicPiece.part
  split
  · exact P536.cell_compact _
  · exact P536.slice_compact _ _ _
  · exact P536.slice_compact _ _ _
  · exact P536.slice_compact _ _ _
  · exact P536.cell_compact _

theorem part_toBase (x : PalmSample) (p : MosaicPiece x) (b : Bool) (s t : ℚ) :
    (P536.withBit x b p).part s t = p.part s t := by
  have hp := P536.panel_toBase x p b
  have hc := P536.cell_toBase x p b
  obtain ⟨q,a,e,z,w,l,i,j⟩ := p
  cases q with
  | sweep a' t' u' =>
    exact P536.cell_toBase x
      { (⟨.sweep a' t' u',a,e,z,w,l,i,j⟩ : MosaicPiece x) with
        before := MosaicPiece.eventBefore ⟨.sweep a' t' u',a,e,z,w,l,i,j⟩ ⌊(s : ℝ) * l.length⌋₊
        events := (l.drop ⌊(s : ℝ) * l.length⌋₊).take
          (⌊(t : ℝ) * l.length⌋₊ - ⌊(s : ℝ) * l.length⌋₊) } b
  | central _ _ | chunk _ _ _ _ =>
    exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) =>
      r.slice (i + ⌊(s : ℝ) * ((j - i : ℕ) : ℝ)⌋₊) (i + ⌊(t : ℝ) * ((j - i : ℕ) : ℝ)⌋₊)) hp
  | face _ _ =>
    exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) =>
      r.slice ⌊(s : ℝ) * r.outer⌋₊ ⌊(t : ℝ) * r.outer⌋₊) hp
  | _ => exact hc

/-- The part of piece number k of the block, read from the code of the pieces. -/
def codePart (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ) (d : P536.Code) :
    Set (ST1.FlagSphere d.map.1.val) :=
  ((((c.groups.getD b.val [])[k]?).bind fun i => d.2.2.2[i]?).map (·.part s (min t 1))).getD ∅

theorem codePart_compact (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ)
    (d : P536.Code) : IsCompact (codePart c b k s t d) :=
  P536.getD_compact _ _ fun p => part_compact p s (min t 1)

theorem codePart_eq (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ)
    (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    codePart c b k s t (P536.codeOf P c.key.requests x m) = refinedCell c b x P m (.inr (k,s,t)) := by
  have key : (((c.groups.getD b.val [])[k]?).bind fun i =>
      (P536.codeOf P c.key.requests x m).2.2.2[i]?) =
        (blockPiece c b x P m k).map (P536.toBase x) := by
    refine (congrArg (Option.bind _) (funext fun i => List.getElem?_map)).trans ?_
    change _ = (((c.groups.getD b.val [])[k]?).bind fun i =>
      (finiteMosaicPieces x P c.key.requests m)[i]?).map (P536.toBase x)
    cases (c.groups.getD b.val [])[k]? <;> rfl
  refine (congrArg (fun o : Option (MosaicPiece (P536.base x.2.1.1.1 x.2.2)) =>
    (o.map (·.part s (min t 1))).getD ∅) key).trans ?_
  change _ = ((blockPiece c b x P m k).map (·.part s (min t 1))).getD ∅
  cases blockPiece c b x P m k with
  | none => rfl
  | some p => exact part_toBase x p _ s (min t 1)

/-! Callers below the entries. -/

/-- The descendant of a coded caller; the area marks are not read. -/
def descendCode (a : S12.Address) (q : Option P551.CallerCode × Seeds) : Option P551.CallerCode :=
  match q.1 with
  | none => none
  | some ⟨k,M,d⟩ => (descendCaller (k := k) (⟨M,ST1.cornerMarks _⟩,q.2) d a).map fun e => ⟨k,M,e⟩

theorem descendCode_measurable (a : S12.Address) : Measurable (descendCode a) := by
  apply measurable_from_prod_countable_right
  rintro (_ | ⟨k,M,d⟩)
  · exact measurable_const
  · exact (measurable_of_countable (fun o : Option (FanCaller (ST1.representative M)) =>
      o.map fun e => (⟨k,M,e⟩ : P551.CallerCode))).comp
        (P564.descendCaller_measurable (⟨M,ST1.cornerMarks _⟩ : ST1.Sample (ST4.size k)) a d)

/-- Size and class of the map, with a coded caller. -/
abbrev CellCode := (Σ k : ℕ, ST1.F (ST4.size k)) × Option P551.CallerCode
local instance classMS : MeasurableSpace (Σ k : ℕ, ST1.F (ST4.size k)) := ⊤
local instance classDS : DiscreteMeasurableSpace (Σ k : ℕ, ST1.F (ST4.size k)) := ⟨fun _ => trivial⟩

def cellOf (d : CellCode) : Set (ST1.FlagSphere (ST1.representative d.1.2).1.val) :=
  {q | ∃ e, d.2 = some ⟨d.1.1,d.1.2,e⟩ ∧ q ∈ e.disk.cell}

theorem cellOf_some (k : ℕ) (M : ST1.F (ST4.size k)) (e : FanCaller (ST1.representative M)) :
    cellOf (⟨k,M⟩,some ⟨k,M,e⟩) = e.disk.cell := by
  ext q
  constructor
  · rintro ⟨e',h,hq⟩
    simp only [Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h ▸ hq
  · exact fun hq => ⟨e,rfl,hq⟩

theorem cellOf_none (c : Σ k : ℕ, ST1.F (ST4.size k)) : cellOf (c,none) = ∅ := by
  ext q; simp [cellOf]

theorem cellOf_compact (d : CellCode) : IsCompact (cellOf d) := by
  by_cases h : ∃ e, d.2 = some ⟨d.1.1,d.1.2,e⟩
  · obtain ⟨⟨k,M⟩,o⟩ := d
    obtain ⟨e,he⟩ := h
    change o = some ⟨k,M,e⟩ at he
    rw [he, cellOf_some]
    exact P536.disk_compact _
  · have : cellOf d = ∅ := by
      ext q
      simp only [cellOf, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun ⟨e,he,_⟩ => h ⟨e,he⟩
    rw [this]
    exact isCompact_empty

def callerCode (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (i : ℕ) (a : S12.Address)
    (z : PalmSample × MosaicMarks) : CellCode :=
  (⟨z.1.1,z.1.2.1.1.1⟩,descendCode a (P551.entryCode c P (some b) i z,z.1.2.1.2))

theorem class_measurable :
    Measurable fun x : PalmSample => (⟨x.1,x.2.1.1.1⟩ : Σ k : ℕ, ST1.F (ST4.size k)) := by
  apply P191.measurable_sigma_out
  intro k
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  exact (measurable_of_countable fun M : ST1.F (ST4.size k) =>
    (⟨k,M⟩ : Σ k : ℕ, ST1.F (ST4.size k))).comp (hc.comp (measurable_fst.comp measurable_fst))

theorem callerCode_measurable (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (i : ℕ)
    (a : S12.Address) : Measurable (callerCode c b P i a) := by
  exact (class_measurable.comp measurable_fst).prodMk
    ((descendCode_measurable a).comp ((((P963.Gap2_of c P).2.2.2 (some b) i).1).prodMk
      (P551.palmSeeds_measurable.comp measurable_fst)))

theorem cellOf_eq (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) (a : S12.Address) :
    cellOf (callerCode c b P i a (x,m)) = refinedCell c b x P m (.inl (i,a)) := by
  obtain ⟨k,⟨⟨M,l⟩,u⟩,t⟩ := x
  change cellOf (⟨k,M⟩,descendCode a
      ((cutEntry c ⟨k,⟨⟨M,l⟩,u⟩,t⟩ P m (some b) i).map fun d => ⟨k,M,d⟩,u)) =
    (((cutEntry c ⟨k,⟨⟨M,l⟩,u⟩,t⟩ P m (some b) i).bind fun d =>
      descendCaller (k := k) (⟨M,l⟩,u) d a).map (·.disk.cell)).getD ∅
  cases cutEntry c ⟨k,⟨⟨M,l⟩,u⟩,t⟩ P m (some b) i with
  | none => exact cellOf_none ⟨k,M⟩
  | some d =>
    have hm : descendCaller (k := k) (⟨M,ST1.cornerMarks _⟩,u) d a =
        descendCaller (k := k) (⟨M,l⟩,u) d a := P962.descend_marks (⟨M,l⟩ : ST1.Sample (ST4.size k)) _ u d a
    have h1 : descendCode a (some ⟨k,M,d⟩,u) =
        (descendCaller (k := k) (⟨M,l⟩,u) d a).map fun e => ⟨k,M,e⟩ :=
      congrArg (Option.map fun e => (⟨k,M,e⟩ : P551.CallerCode)) hm
    refine (congrArg
      (β := Set (ST1.FlagSphere (ST1.representative M).1.val))
      (fun o : Option P551.CallerCode => cellOf (⟨k,M⟩,o)) h1).trans ?_
    change _ = ((descendCaller (k := k) (⟨M,l⟩,u) d a).map (·.disk.cell)).getD ∅
    cases descendCaller (k := k) (⟨M,l⟩,u) d a with
    | none => exact cellOf_none ⟨k,M⟩
    | some e => exact cellOf_some k M e

/-! Placed on the sphere. -/

section
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
  (hf : ∀ j, Measurable (x.primary.finite j)) (hc : HasMeasurableCharts x.primary)
include hf hc

theorem refined_hit (c : FiniteChartCode) (b : Fin c.blocks) (j : ℕ) (r : RefineCode)
    {C : Set ST1.Sphere} (hC : IsCompact C) :
    MeasurableSet {z : Ω × MosaicMarks | (x.primary.placement z.1 j ''
      refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 r ∩ C).Nonempty} := by
  have hm : Measurable fun z : Ω × MosaicMarks => (x.primary.finite j z.1,z.2) :=
    ((hf j).comp measurable_fst).prodMk measurable_snd
  rcases r with ⟨i,a⟩ | ⟨k,s,t⟩
  · refine P536.hit_measurable x.primary j (hf j) (hc j).1 (fun d : CellCode => d.1.1)
      (fun d => d.1.2) cellOf cellOf_compact Prod.fst measurable_fst _
      ((callerCode_measurable c b (x.primary.scale j) i a).comp hm) _ (fun z => ?_) hC
    exact congrArg (fun K => (⟨_,_,K⟩ : Σ k, Σ M : ST1.F (ST4.size k),
      Set (ST1.FlagSphere (ST1.representative M).1.val)))
      (cellOf_eq c b (x.primary.finite j z.1) (x.primary.scale j) z.2 i a).symm
  · refine P536.hit_measurable x.primary j (hf j) (hc j).1 (fun d : P536.Code => d.1)
      (fun d => d.2.1) (codePart c b k s t) (codePart_compact c b k s t) Prod.fst measurable_fst _
      ((P536.codeOf_measurable (x.primary.scale j) c.key.requests).comp hm) _ (fun z => ?_) hC
    exact congrArg (fun K => (⟨_,_,K⟩ : Σ k, Σ M : ST1.F (ST4.size k),
      Set (ST1.FlagSphere (ST1.representative M).1.val)))
      (codePart_eq c b k s t (x.primary.finite j z.1) (x.primary.scale j) z.2).symm

/-- The limit places in the chart of the limit sphere. -/
theorem upper_places (c : FiniteChartCode) (b : Fin c.blocks) (r : RefineCode) :
    Measurable fun z : Ω × MosaicMarks => P591.placesOf (spatialUpperLimit fun j =>
      x.primary.placement z.1 j ''
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 r) := by
  have hH : P536.Hits fun (_ : ℕ) (z : Ω × MosaicMarks) => spatialUpperLimit fun j =>
      x.primary.placement z.1 j ''
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 r :=
    P536.Hits.upper fun j _ _ hC => refined_hit x hf hc c b j r hC
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  obtain ⟨F,hF,hF',hFU,-⟩ := (P591.ballUnion_open i).exists_iUnion_isClosed
  have he : (fun z : Ω × MosaicMarks => P591.placesOf (spatialUpperLimit fun j =>
      x.primary.placement z.1 j ''
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 r) i) ⁻¹' {true} =
      ⋃ n, {z | ((spatialUpperLimit fun j => x.primary.placement z.1 j ''
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 r) ∩ F n).Nonempty} := by
    ext z
    simp only [mem_preimage, P591.placesOf, mem_singleton_iff, decide_eq_true_eq, mem_iUnion,
      mem_ofPred_eq]
    rw [← hFU, inter_iUnion, nonempty_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun n => hH 0 _ (hF n).isCompact

/-- **The places of the refined pieces are Borel** in the sample and the marks, in every chart. -/
theorem blockPlaces_measurable (hs : Measurable x.sphere) (g : ReadChart) (c : FiniteChartCode)
    (b : Fin c.blocks) : Measurable (blockPlaces g x c b) := by
  refine measurable_pi_iff.2 fun r => ?_
  have he : (fun z => blockPlaces g x c b z r) = fun z => P591.gaugeRead g ((x.sphere z.1).1,
      P591.placesOf (spatialUpperLimit fun j => x.primary.placement z.1 j ''
        refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (refineCode r))) := by
    funext z
    change P591.placesOf (spatialUpperLimit fun j => gaugePlacement g x z.1 j '' _) = _
    rw [P591.gaugePlacement_image, P591.gaugeRead_eq]
  rw [he]
  exact (P591.gaugeRead_measurable g).comp
    ((measurable_fst.comp (hs.comp measurable_fst)).prodMk (upper_places x hf hc c b _))
end

end CriticalFK.P886
