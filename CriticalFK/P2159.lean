import CriticalFK.P2159Shape
import CriticalFK.P2119Plan

/-! P2159: `P2119.Gap6`, the place of a nuisance entry in the code of the chart. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2159
open I01 P564 P1598 S03
open P1302 (address_caller last_le_stop callers entered readsTarget codeOf stopStep)
open P2119 (site got header fill full Fine nodeOf listOf getDisk)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {N : ℕ}

theorem node_eq {a : S12.Address} (ha : a ∈ callers c) {d} (hd : mosaicCaller x a = some d) :
    nodeOf c (full c P m N x) a = some (codeOf x.2.1 d (stopStep c x P m a) (entered c x a)
      (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a))) := by
  have h : (callers c)[(callers c).idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 ha), List.getElem_idxOf]
  unfold nodeOf full P1302.chartCode
  simp only [List.getElem?_map, h, Option.map_some, hd, Option.join_some]

/-- The order of the disks of one sweep, by their numbers. -/
def order (p : MosaicPiece x) : List ℕ := (List.range p.events.length).mergeSort fun s t =>
  ((p.events[s]?).map (·.child.filling.1)).getD 0 ≥ ((p.events[t]?).map (·.child.filling.1)).getD 0

theorem order_nodup (p : MosaicPiece x) : (order p).Nodup := (List.mergeSort_perm _ _).nodup_iff.2 List.nodup_range

theorem order_lt {p : MosaicPiece x} {s : ℕ} (h : s ∈ order p) : s < p.events.length :=
  List.mem_range.1 ((List.mergeSort_perm _ _).mem_iff.1 h)

/-- The callers sorted by perimeter are the sorted numbers. -/
theorem sorted_eq {p : MosaicPiece x} {d} (hd : mosaicCaller x p.request.address = some d) :
    ((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort (fun a b => a.disk.filling.1 ≥ b.disk.filling.1) =
      (order p).map fun s => ((p.events[s]?).map (detachedCaller x.2.1 d)).getD d := by
  have h1 : (List.range p.events.length).filterMap (sweepEntry x p) =
      (List.range p.events.length).map fun s => ((p.events[s]?).map (detachedCaller x.2.1 d)).getD d := by
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun s hs => ?_
    simp [sweepEntry, hd, List.getElem?_eq_getElem (List.mem_range.1 hs)]
  rw [h1, order, List.map_mergeSort]
  intro s hs t ht
  simp [List.getElem?_eq_getElem (List.mem_range.1 hs), List.getElem?_eq_getElem (List.mem_range.1 ht), P505.detachedCaller_disk]

/-- The two kinds of nuisance entries. -/
theorem entry_cases {i n : ℕ} (h : (header c P m x).2 i = some n) :
    (∃ a t, (rq c)[i.unpair.1]? = some (.terminal a t) ∧ i.unpair.2 = 0 ∧ site c P m x i = some (a, none) ∧
      ∃ e, terminalEntry x (pc c x P m i.unpair.1 (.terminal a t)) = some e ∧ fill c P m x i = e.disk.filling) ∨
    ∃ a t u s e, (rq c)[i.unpair.1]? = some (.sweep a t u) ∧ (order (pc c x P m i.unpair.1 (.sweep a t u)))[i.unpair.2]? = some s ∧
      site c P m x i = some (a, some ((pc c x P m i.unpair.1 (.sweep a t u)).first + s)) ∧
      (pc c x P m i.unpair.1 (.sweep a t u)).events[s]? = some e ∧ fill c P m x i = e.child.filling := by
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 (show (nuisanceEntry c x P m i).map (·.disk.filling.1) = some n from h)
  have hf : fill c P m x i = e.disk.filling := by rw [fill, he]; rfl
  unfold nuisanceEntry at he
  dsimp only at he
  by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left hg] at he; cases he
  rw [ite_eq_right hg] at he
  obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨r, hr⟩ : ∃ r, (rq c)[i.unpair.1]? = some r := by
    cases hr : (rq c)[i.unpair.1]? with
    | some r => exact ⟨r, rfl⟩
    | none => rw [P865.pieces_get, P865.pieceAt, hr] at hp; cases hp
  have hp' := hp
  rw [pc_get hr] at hp
  obtain rfl := Option.some.inj hp
  have hs : site c P m x i = site c P m x i := rfl
  conv_rhs at hs => unfold site; rw [ite_eq_right hg, hp']
  cases r with
  | terminal a t =>
    left
    change (if i.unpair.2 = 0 then terminalEntry x (pc c x P m i.unpair.1 (.terminal a t)) else none) = some e at he
    change site c P m x i = (if i.unpair.2 = 0 then some (a, none) else none) at hs
    by_cases hk : i.unpair.2 = 0
    · rw [ite_eq_left hk] at he hs
      exact ⟨a, t, hr, hk, hs, e, he, hf⟩
    · rw [ite_eq_right hk] at he; cases he
  | sweep a t u =>
    right
    set p := pc c x P m i.unpair.1 (.sweep a t u) with hpd
    change (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
      (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[i.unpair.2]? = some e at he
    change site c P m x i = ((order p)[i.unpair.2]?).map fun s => (a, some (p.first + s)) at hs
    cases hd : mosaicCaller x p.request.address with
    | none =>
      have h0 : (List.range p.events.length).filterMap (sweepEntry x p) = [] :=
        List.filterMap_eq_nil_iff.2 fun s _ => by simp [sweepEntry, hd]
      rw [h0] at he; simp at he
    | some d =>
      rw [sorted_eq hd, List.getElem?_map] at he
      obtain ⟨s, hs1, hs2⟩ := Option.map_eq_some_iff.1 he
      rw [hs1] at hs
      have hl := order_lt (List.mem_of_getElem? hs1)
      rw [List.getElem?_eq_getElem hl] at hs2
      refine ⟨a, t, u, s, p.events[s], hr, hs1, hs, List.getElem?_eq_getElem hl, ?_⟩
      rw [hf, ← hs2]
      exact congrArg EmbeddedDisk.filling (P505.detachedCaller_disk ..)
  | _ => rw [pc_request] at he; cases he

/-- The disk of the entry of a terminal is the terminal disk. -/
theorem terminal_fill {q : ℕ} {a t} (hq : (rq c)[q]? = some (.terminal a t)) {e}
    (he : terminalEntry x (pc c x P m q (.terminal a t)) = some e) : e.disk.filling = termDisk c x P m q := by
  obtain ⟨d, hd, he⟩ := Option.bind_eq_some_iff.1 he
  obtain ⟨D, hD, he⟩ := Option.bind_eq_some_iff.1 he
  have hT : termDisk c x P m q = D.filling := by
    unfold termDisk
    rw [pc_get hq, Option.bind_some, MosaicPiece.terminalDisk, hD]; rfl
  rw [hT]
  split_ifs at he with h
  · obtain rfl := Option.some.inj he
    obtain ⟨z, hz, h1⟩ := Option.map_eq_some_iff.1 hD
    rw [hd, Option.map_some, Option.getD_some, ite_eq_left h] at h1
    rw [← h1]
    have h2 : mosaicState x a (pc c x P m q (.terminal a t)).last = some z := hz
    have hd' : mosaicCaller x a = some d := hd
    rw [h.1] at h2
    simp only [mosaicState, hd', Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq] at h2
    rw [← h2]
  · rw [← Option.some.inj he]

/-- A disk of a sweep stands in the code of its caller. -/
theorem sweep_got (G : St c P m x) {q s : ℕ} {a t u} (hq : (rq c)[q]? = some (.sweep a t u)) {e}
    (he : (pc c x P m q (.sweep a t u)).events[s]? = some e) :
    (pc c x P m q (.sweep a t u)).first + s < (pc c x P m q (.sweep a t u)).last ∧
    got c (a, some ((pc c x P m q (.sweep a t u)).first + s)) (full c P m N x) = some e.child.filling := by
  have hmem := pc_mem (x := x) (P := P) (m := m) hq
  have ha : a ∈ callers c := by
    have := address_caller hmem
    rwa [pc_request] at this
  have hstop : (pc c x P m q (.sweep a t u)).last ≤ stopStep c x P m a := by
    have := last_le_stop (c := c) hmem
    rwa [pc_request] at this
  set p := pc c x P m q (.sweep a t u) with hp
  have he' : (((mosaicTrace x a).drop p.first).take (p.last - p.first))[s]? = some e := he
  have hs : s < p.last - p.first := by
    by_contra h
    rw [List.getElem?_take, ite_eq_right h] at he'; cases he'
  rw [List.getElem?_take, ite_eq_left hs, List.getElem?_drop] at he'
  have hne : p.first + s ∉ entered c x a := fun h => by
    have h1 : p.last ≤ p.first + s := G.sweep_free h hq (Nat.le_add_right _ _)
    omega
  refine ⟨by omega, ?_⟩
  obtain ⟨d, hd⟩ := G.caller ha
  unfold got
  dsimp only
  rw [node_eq ha hd, Option.bind_some]
  unfold getDisk
  dsimp only
  rw [ite_eq_right (show p.first + s ∉ (codeOf x.2.1 d _ (entered c x a) _ _).entered from hne), code_steps hd,
    ite_eq_left (by omega), he']
  simp [codeItem, hne]

theorem rest_got (G : St c P m x) {q : ℕ} {a t} (hq : (rq c)[q]? = some (.terminal a t)) :
    got c (a, none) (full c P m N x) = some (termDisk c x P m q) := by
  obtain ⟨ha, h, -⟩ := G.rest_terminal hq
  obtain ⟨d, hd⟩ := G.caller ha
  unfold got
  dsimp only
  rw [node_eq ha hd, Option.bind_some, ← h, restOf, hd]
  rfl

/-- **The place of an entry.** -/
theorem Gap6_of : CriticalFK.P2119.Gap6 := by
  intro c _ hs P _ m N x hx
  have G : St c P m x := ⟨hx.1, hs⟩
  constructor
  · intro i n h
    rcases entry_cases h with ⟨a, t, hq, -, h1, e, he, hf⟩ | ⟨a, t, u, s, e, hq, -, h1, he, hf⟩
    · exact ⟨_, h1, by rw [rest_got G hq, hf, terminal_fill hq he]⟩
    · exact ⟨_, h1, by rw [(sweep_got G hq he).2, hf]⟩
  · intro i i' n n' z h h' hz hz'
    have key : i.unpair.1 = i'.unpair.1 → i.unpair.2 = i'.unpair.2 → i = i' := fun h1 h2 => by
      rw [← Nat.pair_unpair i, ← Nat.pair_unpair i', h1, h2]
    rcases entry_cases h with ⟨a, t, hq, hk, h1, -⟩ | ⟨a, t, u, s, e, hq, ho, h1, he, -⟩ <;>
      rcases entry_cases h' with ⟨a', t', hq', hk', h1', -⟩ | ⟨a', t', u', s', e', hq', ho', h1', he', -⟩ <;>
      rw [hz] at h1 <;> rw [hz', h1] at h1' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at h1'
    · refine key ?_ (hk.trans hk'.symm)
      by_contra hne
      have := G.adm.separate _ _ _ _ hq hq' hne
      unfold MosaicPiece.Separate at this
      rw [pc_request, pc_request] at this
      exact this h1'.1
    · obtain ⟨rfl, h2⟩ := h1'
      have b1 := (sweep_got (N := N) G hq he).1
      have b2 := (sweep_got (N := N) G hq' he').1
      have hj : i.unpair.1 = i'.unpair.1 := by
        by_contra hne
        have := P1302.sweeps_apart (p := pc c x P m _ (.sweep a t u)) (q := pc c x P m _ (.sweep a t' u'))
          (by rw [pc_request]; rfl) (by rw [pc_request]; rfl) (G.adm.separate _ _ _ _ hq hq' hne) (by rw [pc_request, pc_request]; rfl)
        omega
      refine key hj ?_
      rw [← hj, hq] at hq'
      obtain ⟨-, rfl, rfl⟩ := MosaicRequest.sweep.inj (Option.some.inj hq')
      rw [← hj] at ho' h2
      obtain rfl : s = s' := by omega
      have h3 := (List.getElem?_eq_some_iff.1 ho).1
      exact ((order_nodup _).getElem?_inj h3).1 (ho.trans ho'.symm)

end CriticalFK.P2159
#print axioms CriticalFK.P2159.Gap6_of
