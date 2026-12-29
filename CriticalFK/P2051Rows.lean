import CriticalFK.P2051Defs

/-! P2051: the transport rows. In a block without doubled pieces every value of a row is seen in the data of the scene, so two scenes with the same data have
the same LINES (`line_iff`), every slot which an output fills lies on a line (`on_line`), and the code bounds the number of lines (`lines_le`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

/-- No piece stands twice in the list of the block. (True for all charts which the retention makes: their groups are filtered ranges.) -/
def Plain (S : Scene) : Prop := (S.code.groups.getD S.block.val []).Nodup

theorem mem_values {A B : List (ℕ × ℕ)} {rev : Bool} {z : ℤ} : z ∈ transportValues A B rev ↔
    ∃ v a b, (v,a) ∈ A ∧ (v,b) ∈ B ∧ z = (b : ℤ) - (if rev then -1 else 1) * a := by
  simp only [transportValues, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, a⟩, h1, ⟨v', b⟩, ⟨h2, h3⟩, rfl⟩
    dsimp only at h3; subst h3; exact ⟨_, a, b, h1, h2, rfl⟩
  · rintro ⟨v, a, b, h1, h2, rfl⟩; exact ⟨(v, a), h1, (v, b), ⟨h2, rfl⟩, rfl⟩

theorem outputs_le {x : PalmSample} (p : MosaicPiece x) : p.outputs.length ≤ 2 := by
  unfold MosaicPiece.outputs PeelState.freshSides
  repeat' split
  all_goals simp
theorem inputs_le {x : PalmSample} (p : MosaicPiece x) : p.inputs.length ≤ 2 := by
  unfold MosaicPiece.inputs PeelState.freshSides
  repeat' split
  all_goals simp

section one
variable {S : Scene}

abbrev group (S : Scene) : List ℕ := S.code.groups.getD S.block.val []
abbrev chartRow (S : Scene) (j : Fin (S.code.dim S.block)) : SlotRowQuery := S.code.rows[S.block][j]
/-- The value of a row in the data. -/
def value (S : Scene) (j : Fin (S.code.dim S.block)) : ℤ := (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks).1.2 j

theorem port_mem {k : ℕ} {o : Bool} {y : ℕ} {e : ℕ × ℕ} (h : e ∈ port S k o y) :
    y < 2 ∧ ∃ i, (group S)[k]? = some i ∧ port S k o y = chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks (i,o,y) := by
  cases hi : member S k with
  | none => simp [port, hi] at h
  | some i =>
    have e1 : port S k o y = chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks (i,o,y) := by simp [port, hi]
    refine ⟨?_, i, hi, e1⟩
    rw [e1] at h
    unfold chartInterface at h
    split at h
    · simp at h
    · next z _ =>
      by_contra hy
      have : (if o then z.outputs else z.inputs)[y]? = none := by
        apply List.getElem?_eq_none
        cases o
        · exact (inputs_le z).trans (by omega)
        · exact (outputs_le z).trans (by omega)
      simp only [this, Option.getD_none, List.not_mem_nil] at h

theorem rows_shape (hF : S.Fit) : S.code.rows[S.block] = ((group S).flatMap (pieceRows S.code.key.requests) ++
    transportRows S.real.sample S.real.scale S.code.key.requests S.real.marks (group S)).dedup := by
  have hs : S.code.rows = S.code.groups.map fun g => (g.flatMap (pieceRows S.code.key.requests) ++
      transportRows S.real.sample S.real.scale S.code.key.requests S.real.marks g).dedup := by
    conv_lhs => rw [← hF.2.2]
    rfl
  have hb : S.block.val < S.code.groups.length := by
    have := S.block.isLt
    change S.block.val < S.code.rows.length at this
    rwa [hs, List.length_map] at this
  have h1 := congrArg (fun l => l[S.block.val]?) hs
  simp only [List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some] at h1
  have h2 : group S = S.code.groups[S.block.val] := by simp [group, hb]
  rw [h2]
  exact Option.some.inj ((List.getElem?_eq_getElem S.block.isLt).symm.trans h1)

theorem value_eq (hF : S.Fit) (j) : slotRowValue S.code.key S.real.sample S.real.scale S.real.marks (chartRow S j) = some (value S j) :=
  compiledProgram_exact S.code hF.1.1.1 _ _ _ hF.2 S.block j

/-- **Every value of a transport is seen in the data.** -/
theorem row_of (hF : S.Fit) (hP : Plain S) {i k y y' : ℕ} {z : ℤ}
    (h : z ∈ transportValues (port S i true y) (port S k false y') (transportReversed (port S i true y) (port S k false y'))) :
    ∃ j r, localRow ⟨S.code,S.block⟩ (chartRow S j) =
      .transport (i,true,y) (k,false,y') (transportReversed (port S i true y) (port S k false y')) r ∧ value S j = z := by
  obtain ⟨v, a, b, ha, hb, -⟩ := mem_values.1 h
  obtain ⟨hy, i₀, hi, e1⟩ := port_mem ha
  obtain ⟨hy', k₀, hk, e2⟩ := port_mem hb
  rw [e1, e2] at h ⊢
  obtain ⟨r, hr, hz⟩ := List.getElem_of_mem h
  set rev := transportReversed (chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks (i₀,true,y))
    (chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks (k₀,false,y')) with hrev
  have mem : SlotRowQuery.transport (i₀,true,y) (k₀,false,y') rev r ∈ S.code.rows[S.block] := by
    rw [rows_shape hF, List.mem_dedup]
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨(i₀,true,y), List.mem_flatMap.2 ⟨i₀, List.mem_of_getElem? hi, ?_⟩,
      List.mem_flatMap.2 ⟨(k₀,false,y'), List.mem_flatMap.2 ⟨k₀, List.mem_of_getElem? hk, ?_⟩,
      List.mem_flatMap.2 ⟨r, List.mem_range.2 (by rw [← hrev]; exact hr), ?_⟩⟩⟩)
    · interval_cases y <;> simp [piecePorts]
    · interval_cases y' <;> simp [piecePorts]
    · simp [hrev]
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem mem
  have he' : chartRow S ⟨j,hj⟩ = .transport (i₀,true,y) (k₀,false,y') rev r := he
  have idx {n m : ℕ} (hn : (group S)[n]? = some m) : (group S).idxOf m = n := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hn
    rw [← h2]; exact hP.idxOf_getElem _ _
  refine ⟨⟨j,hj⟩, r, ?_, ?_⟩
  · rw [he']
    simp only [localRow]
    rw [idx hi, idx hk]
  · have h1 := value_eq hF ⟨j,hj⟩
    rw [he'] at h1
    simp only [slotRowValue, chartTransport] at h1
    rw [List.getElem?_eq_getElem hr, hz] at h1
    exact (Option.some.inj h1).symm

/-- **A row of the data is a value of a transport.** -/
theorem row_back (hF : S.Fit) {i k y y' r : ℕ} {rev : Bool} {j}
    (h : localRow ⟨S.code,S.block⟩ (chartRow S j) = .transport (i,true,y) (k,false,y') rev r) :
    rev = transportReversed (port S i true y) (port S k false y') ∧ value S j ∈ transportValues (port S i true y) (port S k false y') rev := by
  have hq : chartRow S j ∈ S.code.rows[S.block] := List.getElem_mem j.isLt
  have hv := value_eq hF j
  generalize chartRow S j = q at h hq hv
  cases q <;> simp only [localRow, reduceCtorEq] at h
  rename_i s t rev' r'
  simp only [SlotRowQuery.transport.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, rfl, rfl⟩ := h
  rw [rows_shape hF, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · exfalso
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hq
    unfold pieceRows at hk
    cases hr : (mosaicRequests S.code.key.requests)[k]? with
    | none => simp [hr] at hk
    | some r =>
      simp only [hr] at hk
      cases r <;> simp_all [retainedTerminal, MosaicRequest.isChunk, MosaicRequest.isSweep]
  simp only [transportRows, List.mem_flatMap] at hq
  obtain ⟨s', ⟨i1, m1, h5⟩, t', ⟨i2, m2, h6⟩, r1, h7, hq⟩ := hq
  simp only [List.mem_cons, SlotRowQuery.transport.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hq
  obtain ⟨rfl, rfl, hrev, rfl⟩ := hq
  have e1 : s.1 = i1 := by simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at h5; rcases h5 with rfl | rfl <;> rfl
  have e2 : t.1 = i2 := by simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at h6; rcases h6 with rfl | rfl <;> rfl
  have idx {n m : ℕ} (hm : m ∈ group S) (hn : (group S).idxOf m = n) : member S n = some m := by
    subst hn; exact List.getElem?_idxOf hm
  have p1 : port S i true y = chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks s := by
    simp only [port, idx (e1 ▸ m1) h1, Option.map_some, Option.getD_some]; rw [← h2]
  have p2 : port S k false y' = chartInterface S.real.sample S.real.scale S.code.key.requests S.real.marks t := by
    simp only [port, idx (e2 ▸ m2) h3, Option.map_some, Option.getD_some]; rw [← h4]
  rw [p1, p2]
  exact ⟨hrev, List.mem_of_getElem? hv⟩

/-- The size of a terminal disk is seen in the data. -/
theorem term_of (hF : S.Fit) (hP : Plain S) {k : ℕ} {a t} (h : request S k = some (.terminal a t)) :
    ∃ j p D, localRow ⟨S.code,S.block⟩ (chartRow S j) = .terminal k ∧ S.piece k = some p ∧ p.terminalDisk = some D ∧ value S j = D.1 := by
  obtain ⟨i, hi, hr⟩ := Option.bind_eq_some_iff.1 h
  have mem : SlotRowQuery.terminal i ∈ S.code.rows[S.block] := by
    rw [rows_shape hF, List.mem_dedup]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_of_getElem? hi, ?_⟩)
    simp [pieceRows, hr, retainedTerminal]
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem mem
  have he' : chartRow S ⟨j,hj⟩ = .terminal i := he
  have h1 := value_eq hF ⟨j,hj⟩
  rw [he'] at h1
  simp only [slotRowValue, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h1
  obtain ⟨D, ⟨p, h2, h3⟩, h4⟩ := h1
  refine ⟨⟨j,hj⟩, p, D, ?_, ?_, h3, h4.symm⟩
  · rw [he']
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
    simp only [localRow]
    congr 1
    rw [← h2]; exact hP.idxOf_getElem _ _
  · exact Option.bind_eq_some_iff.2 ⟨i, hi, h2⟩

theorem term_back (hF : S.Fit) {k : ℕ} {j} (h : localRow ⟨S.code,S.block⟩ (chartRow S j) = .terminal k) :
    ∃ p D, S.piece k = some p ∧ p.terminalDisk = some D ∧ value S j = D.1 := by
  have hq : chartRow S j ∈ S.code.rows[S.block] := List.getElem_mem j.isLt
  have hv := value_eq hF j
  generalize chartRow S j = q at h hq hv
  cases q <;> simp only [localRow, reduceCtorEq, SlotRowQuery.terminal.injEq] at h
  rename_i i
  simp only [slotRowValue, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hv
  obtain ⟨D, ⟨p, h2, h3⟩, h4⟩ := hv
  refine ⟨p, D, Option.bind_eq_some_iff.2 ⟨i, ?_, h2⟩, h3, h4.symm⟩
  subst h
  refine List.getElem?_idxOf ?_
  rw [rows_shape hF, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨l, hl, hk⟩ := List.mem_flatMap.1 hq
    unfold pieceRows at hk
    cases hr : (mosaicRequests S.code.key.requests)[l]? with
    | none => simp [hr] at hk
    | some r =>
      simp only [hr] at hk
      cases r <;> simp_all [retainedTerminal, MosaicRequest.isChunk, MosaicRequest.isSweep]
  · simp [transportRows, List.mem_flatMap] at hq
end one

section two
variable {S S' : Scene}

theorem same_type (h : S.data = S'.data) : I01.SameLocal ⟨S.code,S.block⟩ ⟨S'.code,S'.block⟩ :=
  sameLocal_of_number (congrArg Prod.fst h)
theorem kinds_of {q q' : LocalChartType} (h : I01.SameLocal q q') : blockKinds q = blockKinds q' := by first | exact h.1 | exact h.2.1
theorem rows_of {q q' : LocalChartType} (h : I01.SameLocal q q') : (q.1.rows[q.2]).map (localRow q) = (q'.1.rows[q'.2]).map (localRow q') := by
  first | exact h.2.1 | exact h.2.2.1

/-- Rows with the same number are the same. -/
theorem row_same (h : S.data = S'.data) (j : Fin (S.code.dim S.block)) : ∃ j' : Fin (S'.code.dim S'.block), j'.val = j.val ∧
    localRow ⟨S'.code,S'.block⟩ (chartRow S' j') = localRow ⟨S.code,S.block⟩ (chartRow S j) ∧ value S' j' = value S j := by
  have h1 := rows_of (same_type h)
  have hl : S.code.dim S.block = S'.code.dim S'.block := by
    have := congrArg List.length h1
    rwa [List.length_map, List.length_map] at this
  have hj : j.val < S'.code.dim S'.block := hl ▸ j.isLt
  have h2 : List.ofFn (value S) = List.ofFn (value S') := congrArg (fun d : Data => d.2.2.2.1) h
  refine ⟨⟨j, hj⟩, rfl, ?_, ?_⟩
  · have h3 := congrArg (fun l => l[j.val]?) h1
    simp only [List.getElem?_map] at h3
    rw [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem hj] at h3
    exact (Option.some.inj h3).symm
  · have h3 := congrArg (fun l => l[j.val]?) h2
    simp only [List.getElem?_ofFn] at h3
    rw [dite_eq_left j.isLt, dite_eq_left hj] at h3
    exact (Option.some.inj h3).symm

theorem kind_eq (h : S.data = S'.data) (k : ℕ) : (request S k).map requestKind = (request S' k).map requestKind := by
  have key (T : Scene) : (request T k).map requestKind = ((blockKinds ⟨T.code,T.block⟩)[k]?).bind fun r => r.map Prod.fst := by
    unfold request member blockKinds
    rw [List.getElem?_map]
    cases (T.code.groups.getD T.block.val [])[k]? with
    | none => rfl
    | some i =>
      simp only [Option.bind_some, Option.map_some]
      cases (mosaicRequests T.code.key.requests)[i]? <;> rfl
  rw [key, key, kinds_of (same_type h)]

theorem line_mono (hF : S.Fit) (hF' : S'.Fit) (hP : Plain S) (h : S.data = S'.data) {k y : ℕ} {q : ℕ × ℕ} {σ w : ℤ} (hl : Line S k y q σ w) :
    Line S' k y q σ w := by
  obtain ⟨y', z, hz, hl⟩ := hl
  obtain ⟨j, r, h1, h2⟩ := row_of hF hP hz
  obtain ⟨j', -, h3, h4⟩ := row_same h j
  obtain ⟨h5, h6⟩ := row_back hF' (h3.trans h1)
  rw [h4, h2, h5] at h6
  refine ⟨y', z, h6, ?_⟩
  rw [← h5]
  have hk := kind_eq h k
  cases e : request S k with
  | none => simp [e] at hl
  | some u =>
    cases e' : request S' k with
    | none => simp [e, e'] at hk
    | some u' =>
      rw [e, e'] at hk
      cases u <;> cases u' <;>
        first
        | (exfalso; simp [requestKind] at hk; done)
        | (exfalso; simp only [e] at hl; done)
        | simp only [e] at hl
      · exact hl
      · obtain ⟨hy, hl⟩ := hl
        refine ⟨hy, hl.imp id ?_⟩
        rintro ⟨e1, e2, p, D, e3, e4, e5⟩
        obtain ⟨j, p₁, D₁, g1, g2, g3, g4⟩ := term_of hF hP e
        obtain rfl := Option.some.inj (e3.symm.trans g2)
        obtain rfl := Option.some.inj (e4.symm.trans g3)
        obtain ⟨j', -, g5, g6⟩ := row_same h j
        obtain ⟨p', D', g7, g8, g9⟩ := term_back hF' (g5.trans g1)
        refine ⟨e1, e2, p', D', g7, g8, ?_⟩
        have : (D'.1 : ℤ) = D.1 := by rw [← g9, g6, g4]
        rw [this]; exact e5

/-- **Same data, same lines.** -/
theorem line_iff (hF : S.Fit) (hF' : S'.Fit) (hP : Plain S) (hP' : Plain S') (h : S.data = S'.data) (k y : ℕ) (q : ℕ × ℕ) (σ w : ℤ) :
    Line S k y q σ w ↔ Line S' k y q σ w := ⟨line_mono hF hF' hP h, line_mono hF' hF hP' h.symm⟩
end two

section lines
variable {S : Scene}

theorem line_sign {k y : ℕ} {q : ℕ × ℕ} {σ w : ℤ} (h : Line S k y q σ w) : σ = 1 ∨ σ = -1 := by
  have hs (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
  obtain ⟨y', z, -, h⟩ := h
  dsimp only at h
  split at h
  · rw [h.2.1]; exact hs _
  · rcases h with ⟨-, ⟨-, h, -⟩ | ⟨-, h, -⟩⟩
    · rw [h]; exact hs _
    · rw [h]
      rcases hs (transportReversed (port S q.1 true q.2) (port S k false y')) with e | e <;> rw [e] <;> simp
  · exact h.elim

/-- The line of a row. -/
def lineOf (S : Scene) (k y : ℕ) (j : Fin (S.code.dim S.block)) : (ℕ × ℕ) × ℤ × ℤ :=
  match localRow ⟨S.code,S.block⟩ (chartRow S j) with
  | .transport s t rev _ => match request S k with
    | some (.sweep _ _ _) => ((s.1,s.2.2),sgn rev,value S j)
    | some (.terminal _ _) => if t.2.2 = 0 then ((s.1,s.2.2),sgn rev,value S j) else
        ((s.1,s.2.2),-sgn rev,((((S.piece k).bind (·.terminalDisk)).map (fun D => (D.1 : ℤ))).getD 0) - value S j)
    | _ => ((0,0),0,0)
  | _ => ((0,0),0,0)

/-- **The code bounds the number of lines.** -/
theorem lines_le (hF : S.Fit) (hP : Plain S) (k y : ℕ) :
    {l : (ℕ × ℕ) × ℤ × ℤ | Line S k y l.1 l.2.1 l.2.2}.encard ≤ S.code.dim S.block := by
  have hsub : {l : (ℕ × ℕ) × ℤ × ℤ | Line S k y l.1 l.2.1 l.2.2} ⊆ range (lineOf S k y) := by
    rintro ⟨⟨i, y₁⟩, σ, w⟩ ⟨y', z, hz, h⟩
    obtain ⟨j, r, h1, h2⟩ := row_of hF hP hz
    refine ⟨j, ?_⟩
    dsimp only at h
    unfold lineOf
    rw [h1]
    split at h
    · next e => simp only [e]; rw [h.2.1, h.2.2, h2]
    · next e =>
      simp only [e]
      rcases h with ⟨-, ⟨e1, e2, e3⟩ | ⟨e1, e2, p, D, e3, e4, e5⟩⟩
      · rw [ite_eq_left e1, e2, e3, h2]
      · rw [ite_eq_right (by omega), e2, e5, h2, e3]
        simp [e4]
    · exact h.elim
  refine (encard_le_encard hsub).trans ?_
  rw [← image_univ]
  refine (encard_image_le _ _).trans ?_
  simp

/-- **A slot which an output fills lies on a line.** -/
theorem on_line {k y n v p : ℕ} {q : ℕ × ℕ} (hs : Slot S k y n v) (hv : (v,p) ∈ port S q.1 true q.2)
    (hT : ∀ a t, request S k = some (.terminal a t) → ∃ pc D, S.piece k = some pc ∧ pc.terminalDisk = some D ∧
      ((v,n) ∈ port S k false 0 ∨ ∃ m, (v,m) ∈ port S k false 1 ∧ n + m = D.1)) :
    ∃ σ w, Line S k y q σ w ∧ (n : ℤ) = σ * p + w := by
  cases e : request S k with
  | none => simp [Slot, e] at hs
  | some u =>
    cases u with
    | sweep a t r =>
      simp only [Slot, e] at hs
      refine ⟨sgn (transportReversed (port S q.1 true q.2) (port S k false y)), (n : ℤ) - sgn (transportReversed (port S q.1 true q.2) (port S k false y)) * p, ⟨y, _, mem_values.2 ⟨v, p, n, hv, hs, rfl⟩, ?_⟩, ?_⟩
      · rw [e]; exact ⟨rfl, rfl, rfl⟩
      · ring
    | terminal a t =>
      have hy : y = 0 := by simp only [Slot, e] at hs; exact hs.1
      obtain ⟨pc, D, h1, h2, h3 | ⟨m, h3, h4⟩⟩ := hT a t e
      · refine ⟨sgn (transportReversed (port S q.1 true q.2) (port S k false 0)), (n : ℤ) - sgn (transportReversed (port S q.1 true q.2) (port S k false 0)) * p, ⟨0, _, mem_values.2 ⟨v, p, n, hv, h3, rfl⟩, ?_⟩, ?_⟩
        · rw [e]; exact ⟨hy, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · ring
      · refine ⟨-sgn (transportReversed (port S q.1 true q.2) (port S k false 1)), (D.1 : ℤ) - (m - sgn (transportReversed (port S q.1 true q.2) (port S k false 1)) * p), ⟨1, _, mem_values.2 ⟨v, p, m, hv, h3, rfl⟩, ?_⟩, ?_⟩
        · rw [e]; exact ⟨hy, Or.inr ⟨rfl, rfl, pc, D, h1, h2, rfl⟩⟩
        · have : (n : ℤ) + m = D.1 := by exact_mod_cast h4
          linarith
    | _ => simp [Slot, e] at hs
end lines
end CriticalFK.P2051
