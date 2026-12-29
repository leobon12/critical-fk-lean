import CriticalFK.P1192Defs
import CriticalFK.P564DiskCode
import CriticalFK.P656Boundary

/-! P1192: exact facts about the readers of the entries: the order is read from the labels, a terminal of
a block and a nuisance terminal are read by `terminalRead`, all other nuisance pieces have no entry. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1192
open I01 P564

theorem orderOf_caller {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) :
    (callerMode x d).2.2.2 = orderOf (callerMode x d).2.2.1 := by
  unfold callerMode
  split_ifs with h
  · rfl
  · funext n
    simp only [callerNode, orderOf]
    cases d.targetAt x n.unpair.1 with
    | none => rfl
    | some s => cases d.targetAt x n.unpair.2 with
      | none => rfl
      | some t =>
        dsimp only
        rcases Nat.eq_zero_or_pos d.disk.filling.1 with hp | hp
        · have hb : d.disk.boundary = [] := List.eq_nil_of_length_eq_zero (by
            rw [P656.boundary_length, hp])
          simp [hb]
        · have hp' : (0:ℝ) < d.disk.filling.1 := by exact_mod_cast hp
          have : (d.disk.boundary.idxOf s : ℝ) / d.disk.filling.1 ≤
              (d.disk.boundary.idxOf t : ℝ) / d.disk.filling.1 ↔
              d.disk.boundary.idxOf s ≤ d.disk.boundary.idxOf t := by
            rw [div_le_div_iff_of_pos_right hp', Nat.cast_le]
          simp only [this]

theorem orderOf_read {k : ℕ} (x : FiniteSample k) (s : Option (Bool × Bool))
    (o : Option (FanCaller (ST1.representative x.1.1))) :
    (signedMode s ((o.map (callerMode x)).getD freshMode)).2.2.2 =
      orderOf (signedMode s ((o.map (callerMode x)).getD freshMode)).2.2.1 := by
  cases o with
  | none => rfl
  | some d => exact orderOf_caller x d

/-- The first entries of a block are its terminals, in their fixed order. -/
theorem blockDisk_terminal {c : FiniteChartCode} {b : Fin c.blocks} (a : BlockAtom c b) {i : ℕ}
    (hi : i < (compiledLayout c b).terminals.length) :
    i < (blockDisks a).length ∧ (blockDiskAt a i).2 = (false,i,0) := by
  have h1 : i < (List.ofFn fun i : Fin (compiledLayout c b).terminals.length =>
      ((a.2 i,(false,i.val,0)) : BlockDisk)).length := by simpa using hi
  constructor
  · unfold blockDisks
    rw [List.length_append]
    exact h1.trans_le (Nat.le_add_right _ _)
  · unfold blockDiskAt blockDisks
    rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1, Option.getD_some, List.getElem_ofFn]

theorem cutRead_terminal (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ)
    (hi : i < (compiledLayout c b).terminals.length) :
    cutRead c (some b) i = terminalRead c (compiledLayout c b).terminals[i] := by
  funext x P m
  obtain ⟨h1,h2⟩ := blockDisk_terminal (actualBlockAtom c b x P m) hi
  have e1 : cutEntry c x P m (some b) i =
      ((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]?).bind
        (terminalEntry x) := by
    simp only [cutEntry, blockEntry, not_le.2 h1, ite_false, h2, Bool.false_eq_true,
      List.getElem?_eq_getElem hi]
    rfl
  have e2 : cutSign c x P m (some b) i =
      ((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]?).bind
        (terminalSign x) := by
    simp only [cutSign, not_le.2 h1, ite_false, h2, Bool.false_eq_true, List.getElem?_eq_getElem hi]
    rfl
  simp only [cutRead, terminalRead, e1, e2]

theorem read_request (x : PalmSample) (P : ℝ) (qs : MosaicRequests) (m : MosaicMarks) (i : ℕ)
    (q : MosaicRequest) : (readMosaicPiece x P qs m i q).request = q := by
  cases q <;> simp only [readMosaicPiece]
  all_goals split <;> rfl

theorem pieces_get (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (t : ℕ) :
    ((finiteMosaicPieces x P c.key.requests m)[t]?).map (·.request) = requestAt c t := by
  unfold finiteMosaicPieces requestAt
  rw [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_map]
  cases (mosaicRequests c.key.requests)[t]? with
  | none => rfl
  | some q => simp [read_request]

/-- A nuisance entry which is neither a terminal nor a disk of a sweep is absent. -/
theorem cutRead_absent (c : FiniteChartCode) (i : ℕ)
    (h : (∃ g ∈ c.groups, i.unpair.1 ∈ g) ∨
      ((∀ a t u, requestAt c i.unpair.1 ≠ some (.sweep a t u)) ∧
        (i.unpair.2 ≠ 0 ∨ ∀ a t, requestAt c i.unpair.1 ≠ some (.terminal a t)))) :
    cutRead c none i = fun _ _ _ => (freshMode,none) := by
  funext x P m
  have key : cutEntry c x P m none i = none ∧ cutSign c x P m none i = none := by
    simp only [cutEntry, cutSign, nuisanceEntry_eq]
    rcases h with h | ⟨h1,h2⟩
    · simp only [h, ite_true, true_or, and_self]
    · by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
      · simp only [hg, ite_true, true_or, and_self]
      · simp only [hg, ite_false, false_or]
        have hr := pieces_get c x P m i.unpair.1
        cases hp : (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? with
        | none => exact ⟨rfl,by split <;> rfl⟩
        | some p =>
          rw [hp] at hr
          simp only [Option.map_some] at hr
          rw [← hr] at h1 h2
          simp only [Option.bind_some, Option.bind_eq_bind]
          obtain ⟨q,_,_,_,_,_,_,_⟩ := p
          cases q with
          | sweep a t u => exact absurd rfl (h1 a t u)
          | terminal a t =>
            have h3 : i.unpair.2 ≠ 0 := h2.resolve_right fun h => h a t rfl
            simp [pieceEntry, h3]
          | _ => exact ⟨rfl,by split <;> rfl⟩
  simp only [cutRead, key.1, key.2]
  rfl

theorem cutRead_nuisance (c : FiniteChartCode) (i : ℕ) (hg : ¬ ∃ g ∈ c.groups, i.unpair.1 ∈ g)
    (h0 : i.unpair.2 = 0) {a : S12.Address} {t : MosaicTime}
    (h : requestAt c i.unpair.1 = some (.terminal a t)) :
    cutRead c none i = terminalRead c i.unpair.1 := by
  funext x P m
  have hr := pieces_get c x P m i.unpair.1
  have e1 : cutEntry c x P m none i =
      ((finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?).bind (terminalEntry x) := by
    simp only [cutEntry, nuisanceEntry_eq, hg, ite_false]
    cases hp : (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? with
    | none => rfl
    | some p =>
      rw [hp, h] at hr
      have hq := Option.some.inj hr
      simp only [Option.bind_some, pieceEntry, hq, h0, ite_true]
  have e2 : cutSign c x P m none i =
      ((finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?).bind (terminalSign x) := by
    simp only [cutSign, hg, h0, ne_eq, not_true_eq_false, or_self, ite_false]
    rfl
  simp only [cutRead, terminalRead, e1, e2]

/-- A terminal row of a realized chart belongs to a terminal request. -/
theorem terminal_request {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) {t : ℕ} (ht : t ∈ (compiledLayout c b).terminals) :
    ∃ a τ, requestAt c t = some (.terminal a τ) := by
  have h1 : SlotRowQuery.terminal t ∈ c.rows[b] := by
    simp only [compiledLayout, List.mem_dedup, List.mem_filterMap] at ht
    obtain ⟨q,hq,h⟩ := ht
    cases q <;> simp_all
  have h2 : c.rows[b] ∈ c.rows := List.getElem_mem _
  have h3 : c.rows = c.groups.map fun g =>
      (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup :=
    (congrArg FiniteChartCode.rows hx.2).symm
  have h4 : ∀ r ∈ c.rows, ∃ g, (g.flatMap (pieceRows c.key.requests) ++
      transportRows x P c.key.requests m g).dedup = r := by
    rw [h3]
    intro r hr
    obtain ⟨g,-,hg⟩ := List.mem_map.1 hr
    exact ⟨g,hg⟩
  obtain ⟨g,hg⟩ := h4 _ h2
  rw [← hg, List.mem_dedup, List.mem_append] at h1
  rcases h1 with h1 | h1
  · obtain ⟨i,-,hi⟩ := List.mem_flatMap.1 h1
    unfold pieceRows at hi
    unfold requestAt
    cases hq : (mosaicRequests c.key.requests)[i]? with
    | none => rw [hq] at hi; simp at hi
    | some q =>
      rw [hq] at hi
      have hr : retainedTerminal c.key.requests i = true ∧ t = i := by
        simp only [List.mem_append] at hi
        rcases hi with (hi | hi) | hi
        · split_ifs at hi <;> simp at hi
        · split_ifs at hi <;> simp at hi
        · split_ifs at hi with h
          · exact ⟨h,by simpa using hi⟩
          · simp at hi
      obtain ⟨hr,rfl⟩ := hr
      unfold retainedTerminal at hr
      rw [hq] at hr ⊢
      cases q <;> simp_all
  · simp only [transportRows, List.mem_flatMap] at h1
    obtain ⟨_,_,_,_,_,_,h⟩ := h1
    simp at h

#print axioms cutRead_terminal
#print axioms cutRead_absent
#print axioms terminal_request
end CriticalFK.P1192
