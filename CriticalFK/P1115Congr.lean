import CriticalFK.P536
import CriticalFK.P532Measurability

/-! P1115: admissibility of a finite mosaic reads the tape only through the callers at the
prefixes of the request addresses, and through the test 0 < seed < 1 at their sources. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1115
open I01 P564

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M}

/-- The source seed of the caller at `a` exists and is an interior point. -/
def sourceOk (x : PalmSample) (a : S12.Address) : Prop :=
  match mosaicCaller x a with
  | none => False
  | some c => 0 < sourceSeed x.2.1.2 c.disk.key ∧ sourceSeed x.2.1.2 c.disk.key < 1

theorem cell_conv (p : MosaicPiece (tapeAt M t u)) : (conv u v p).cell = p.cell :=
  (P536.cell_toBase (tapeAt M t v) (conv u v p)).symm.trans (P536.cell_toBase (tapeAt M t u) p)

theorem owned_conv (p : MosaicPiece (tapeAt M t u)) :
    (conv u v p).ownedDarts = p.ownedDarts := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q <;> rfl

theorem separate_conv (p q : MosaicPiece (tapeAt M t u)) :
    (conv u v p).Separate (conv u v q) ↔ p.Separate q := by
  obtain ⟨r,a,b,z,w,l,i,j⟩ := p
  obtain ⟨r',a',b',z',w',l',i',j'⟩ := q
  cases r <;> cases r' <;> exact Iff.rfl

theorem apart_conv (p q : MosaicPiece (tapeAt M t u)) :
    (conv u v p).Apart (conv u v q) ↔ p.Apart q := by
  have hp := cell_conv (v := v) p
  have hq := cell_conv (v := v) q
  unfold MosaicPiece.Apart
  rw [hp, hq]

theorem predecessor_conv (l : List (MosaicPiece (tapeAt M t u))) (i : ℕ) :
    piecePredecessor (l.map (conv u v)) i = piecePredecessor l i := by
  unfold piecePredecessor
  refine congrArg List.getLast? (List.filter_congr fun j _ => ?_)
  rw [List.getElem?_map, List.getElem?_map]
  cases l[j]? with
  | none => rfl
  | some p =>
    cases l[i]? with
    | none => rfl
    | some q =>
      obtain ⟨_,_,_,z,_,_,_,_⟩ := q
      cases z <;> rfl

theorem validTime_congr {a : S12.Address} (h : callerData M t a u = callerData M t a v)
    (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (s : MosaicTime) :
    ValidTime (tapeAt M t v) P q m a s ↔ ValidTime (tapeAt M t u) P q m a s := by
  simp only [ValidTime, designatedStep_congr h]

/-- The clause of a fresh piece. -/
theorem freshClause_iff (x : PalmSample) (a : S12.Address) (R : Prop) :
    (∃ c, mosaicCaller x a = some c ∧ c.fresh = true ∧ 0 < sourceSeed x.2.1.2 c.disk.key ∧
      sourceSeed x.2.1.2 c.disk.key < 1 ∧ R) ↔
    ((mosaicCaller x a).map (·.fresh)).getD false = true ∧ sourceOk x a ∧ R := by
  unfold sourceOk
  cases mosaicCaller x a with
  | none => simp
  | some c => simp [and_assoc]

theorem valid_conv (P : ℝ) (qs : MosaicRequests) (m : MosaicMarks)
    (p : MosaicPiece (tapeAt M t u))
    (h : callerData M t p.request.address u = callerData M t p.request.address v)
    (hs : sourceOk (tapeAt M t u) p.request.address ↔ sourceOk (tapeAt M t v) p.request.address) :
    (conv u v p).Valid P qs m ↔ p.Valid P qs m := by
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | fresh a =>
    have hc : mosaicCaller (tapeAt M t u) a = mosaicCaller (tapeAt M t v) a := congrArg Prod.fst h
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    refine (freshClause_iff (tapeAt M t v) a _).trans
      (Iff.trans ?_ (freshClause_iff (tapeAt M t u) a _).symm)
    exact and_congr (by rw [hc]) (and_congr hs.symm Iff.rfl)
  | sweep a s r =>
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (validTime_congr h P qs m s) (and_congr (validTime_congr h P qs m r) Iff.rfl))))
  | terminal a s =>
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (validTime_congr h P qs m s) Iff.rfl)))
  | _ => exact Iff.rfl

theorem instruction_conv (P : ℝ) (m : MosaicMarks) (i : ℕ) (p : MosaicPiece (tapeAt M t u))
    (hs : sourceOk (tapeAt M t u) p.request.address ↔ sourceOk (tapeAt M t v) p.request.address) :
    ((conv u v p).instruction P m i).Interior ↔ (p.instruction P m i).Interior := by
  obtain ⟨q,a,b,z,w,l,i',j⟩ := p
  cases q with
  | fresh a =>
    have key : ∀ x : PalmSample,
        (0 < ((mosaicCaller x a).map (fun c => sourceSeed x.2.1.2 c.disk.key)).getD 0 ∧
          ((mosaicCaller x a).map (fun c => sourceSeed x.2.1.2 c.disk.key)).getD 0 < 1) ↔
        sourceOk x a := by
      intro x
      unfold sourceOk
      cases mosaicCaller x a <;> simp
    exact (key _).trans (hs.symm.trans (key _).symm)
  | _ => exact Iff.rfl

theorem polygon_conv (P : ℝ) (m : MosaicMarks) (i : ℕ) (p : MosaicPiece (tapeAt M t u)) :
    ((conv u v p).instruction P m i).polygon = (p.instruction P m i).polygon ∧
      ((conv u v p).instruction P m i).isTerminal = (p.instruction P m i).isTerminal := by
  obtain ⟨q,a,b,z,w,l,i',j⟩ := p
  cases q <;> exact ⟨rfl,rfl⟩

theorem piece_request {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P h m) : p.request ∈ mosaicRequests h := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 hp
  exact request_mem hi

/-- Two tapes which agree at all prefixes of the request addresses. -/
structure Agree (h : ℕ) (u v : Tape M) (t : ST1.Flag (ST4.size k)) : Prop where
  data : ∀ q ∈ mosaicRequests h, callerData M t q.address u = callerData M t q.address v
  source : ∀ q ∈ mosaicRequests h,
    (sourceOk (tapeAt M t u) q.address ↔ sourceOk (tapeAt M t v) q.address)
  caller : ∀ q ∈ mosaicRequests h, ∀ i ≤ q.address.length,
    mosaicCaller (tapeAt M t u) (q.address.take i) = mosaicCaller (tapeAt M t v) (q.address.take i)

theorem Agree.symm {h : ℕ} (a : Agree h u v t) : Agree h v u t :=
  ⟨fun q hq => (a.data q hq).symm, fun q hq => (a.source q hq).symm,
    fun q hq i hi => (a.caller q hq i hi).symm⟩

section Clauses
variable {h : ℕ} (a : Agree h u v t) (P : ℝ) (m : MosaicMarks)
include a

theorem pieces_agree : finiteMosaicPieces (tapeAt M t v) P h m =
    (finiteMosaicPieces (tapeAt M t u) P h m).map (conv u v) :=
  finiteMosaicPieces_congr P h m a.data

theorem valid_clause
    (hu : ∀ p ∈ finiteMosaicPieces (tapeAt M t u) P h m, p.Valid P (mosaicRequests h) m) :
    ∀ p ∈ finiteMosaicPieces (tapeAt M t v) P h m, p.Valid P (mosaicRequests h) m := by
  rw [pieces_agree a]
  intro q hq
  obtain ⟨p,hm,rfl⟩ := List.mem_map.1 hq
  have hr := piece_request hm
  exact (valid_conv P _ m p (a.data _ hr) (a.source _ hr)).2 (hu p hm)

theorem separate_clause
    (hu : (finiteMosaicPieces (tapeAt M t u) P h m).Pairwise MosaicPiece.Separate) :
    (finiteMosaicPieces (tapeAt M t v) P h m).Pairwise MosaicPiece.Separate := by
  rw [pieces_agree a, List.pairwise_map]
  exact hu.imp fun {p q} hpq => (separate_conv p q).2 hpq

theorem cover_clause (hu : (⋃ p ∈ finiteMosaicPieces (tapeAt M t u) P h m, p.cell) = Set.univ) :
    (⋃ p ∈ finiteMosaicPieces (tapeAt M t v) P h m, p.cell) = Set.univ := by
  rw [pieces_agree a]
  refine eq_univ_of_forall fun y => ?_
  have hy : y ∈ ⋃ p ∈ finiteMosaicPieces (tapeAt M t u) P h m, p.cell := hu ▸ mem_univ y
  obtain ⟨p,hm,hy⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨conv u v p,List.mem_map.2 ⟨p,hm,rfl⟩,(cell_conv (v := v) p).symm ▸ hy⟩

theorem interior_clause (hu : (finiteMosaic (tapeAt M t u) P h m).Interior) :
    (finiteMosaic (tapeAt M t v) P h m).Interior := by
  intro op ho
  change op ∈ (finiteMosaicPieces (tapeAt M t v) P h m).zipIdx.map
    (fun q => q.1.instruction P m q.2) at ho
  rw [pieces_agree a, List.zipIdx_map, List.map_map] at ho
  obtain ⟨⟨p,i⟩,hm,rfl⟩ := List.mem_map.1 ho
  have hr := piece_request (List.fst_mem_of_mem_zipIdx hm)
  exact (instruction_conv P m i p (a.source _ hr)).2 (hu _ (List.mem_map.2 ⟨(p,i),hm,rfl⟩))

omit a in
theorem schedule_length (w : Tape M) : (finiteMosaic (tapeAt M t w) P h m).schedule.length =
    (finiteMosaicPieces (tapeAt M t w) P h m).length := by
  change (List.map _ (List.zipIdx _)).length = _
  rw [List.length_map, List.length_zipIdx]

theorem length_agree : (finiteMosaic (tapeAt M t v) P h m).schedule.length =
    (finiteMosaic (tapeAt M t u) P h m).schedule.length := by
  rw [schedule_length, schedule_length, pieces_agree a, List.length_map]

theorem ordered_clause (hu : (finiteMosaic (tapeAt M t u) P h m).Ordered) :
    (finiteMosaic (tapeAt M t v) P h m).Ordered := by
  intro i j hj
  change piecePredecessor (finiteMosaicPieces (tapeAt M t v) P h m) i = some j at hj
  rw [pieces_agree a, predecessor_conv] at hj
  rw [length_agree a]
  exact hu i j hj

omit a in
/-- Polygon and kind of the i-th instruction. -/
theorem schedule_tag (w : Tape M) (i : ℕ) :
    ((finiteMosaic (tapeAt M t w) P h m).schedule[i]?).map (fun o => (o.polygon,o.isTerminal)) =
    ((finiteMosaicPieces (tapeAt M t w) P h m)[i]?).map (fun p =>
      ((p.instruction P m i).polygon,(p.instruction P m i).isTerminal)) := by
  change ((List.map (fun q : MosaicPiece (tapeAt M t w) × ℕ => q.1.instruction P m q.2)
    (List.zipIdx _))[i]?).map _ = _
  rw [List.getElem?_map, List.getElem?_zipIdx]
  cases (finiteMosaicPieces (tapeAt M t w) P h m)[i]? with
  | none => rfl
  | some p => simp only [Option.map_some, Nat.zero_add]

theorem tag_agree (i : ℕ) :
    ((finiteMosaic (tapeAt M t v) P h m).schedule[i]?).map (fun o => (o.polygon,o.isTerminal)) =
    ((finiteMosaic (tapeAt M t u) P h m).schedule[i]?).map (fun o => (o.polygon,o.isTerminal)) := by
  rw [schedule_tag, schedule_tag, pieces_agree a, List.getElem?_map]
  cases (finiteMosaicPieces (tapeAt M t u) P h m)[i]? with
  | none => rfl
  | some p => exact congrArg some (Prod.ext (polygon_conv P m i p).1 (polygon_conv P m i p).2)

theorem terminal_clause (hu : (finiteMosaic (tapeAt M t u) P h m).NoTerminalReuse) :
    (finiteMosaic (tapeAt M t v) P h m).NoTerminalReuse := by
  have hl := length_agree a P m
  have hs := tag_agree a P m
  revert hu hl hs
  generalize finiteMosaic (tapeAt M t v) P h m = H
  generalize finiteMosaic (tapeAt M t u) P h m = K
  intro hu hl hs i j hi hj hij hterm
  have ei := hs i
  have ej := hs j
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] at ei
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hl ▸ hj)] at ej
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ei ej
  rw [ei.1, ej.1]
  exact hu i j _ _ hij (ei.2.symm.trans hterm)

theorem disjoint_clause (hu : PiecesDisjoint (tapeAt M t u) P h m) :
    PiecesDisjoint (tapeAt M t v) P h m := by
  obtain ⟨d1,d2,d3⟩ := hu
  unfold PiecesDisjoint
  rw [pieces_agree a]
  refine ⟨List.pairwise_map.2 (d1.imp fun {p q} hpq => ?_),?_,
    List.pairwise_map.2 (d3.imp fun {p q} hpq => (apart_conv p q).2 hpq)⟩
  · rw [owned_conv, owned_conv]
    exact hpq
  · intro q hq
    obtain ⟨p,hm,rfl⟩ := List.mem_map.1 hq
    exact d2 p hm

theorem admissible_mono (hu : finiteMosaicAdmissible (tapeAt M t u) P h m) :
    finiteMosaicAdmissible (tapeAt M t v) P h m := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hu
  refine ⟨h1,valid_clause a P m h2,separate_clause a P m h3,cover_clause a P m h4,
    interior_clause a P m h5,ordered_clause a P m h6,terminal_clause a P m h7,h8,
    disjoint_clause a P m h9,?_⟩
  intro r hr s hs i hi j hj c d hc hd
  exact h10 r hr s hs i hi j hj c d ((a.caller r hr i hi).trans hc)
    ((a.caller s hs j hj).trans hd)

end Clauses

theorem admissible_congr {h : ℕ} (a : Agree h u v t) (P : ℝ) (m : MosaicMarks) :
    finiteMosaicAdmissible (tapeAt M t u) P h m = finiteMosaicAdmissible (tapeAt M t v) P h m :=
  propext ⟨admissible_mono a P m, admissible_mono a.symm P m⟩

end CriticalFK.P1115
