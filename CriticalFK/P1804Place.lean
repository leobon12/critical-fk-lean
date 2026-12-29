import CriticalFK.P1629Compiler
import CriticalFK.P1648Read
import CriticalFK.P1648Outer
import CriticalFK.P1649Child
import CriticalFK.P866Heights

/-! P1804: `P1629.Gap8`. This file: on which rim a new slot is seen first. If the slot is new in the caller `n` and lies on the rim of `a`, then `a` lies
strictly below `n` (`strictly`); if it lies on no shorter rim, then `a` is a child of `n` (`child_of_state`, `child_of_ring`). One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1804
open I01 S08 S03 P799 P873 P872 P866 P1649 P1514
open P865 hiding reqs
open P965 (arc innerBefore)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address}

/-- Prefix and descent agree away from the blue root. -/
theorem under_of_prefix {b : S12.Address} (h : a <+: b) (ha : a ≠ []) : Under a b := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton t s ih =>
    refine ih.tail ⟨s, ?_⟩
    rw [child, ite_eq_right (by simp [ha]), List.append_assoc]

theorem prefix_of_under (h : Under n a) : n <+: a := by
  have := h.length.2
  rw [← this]; exact List.take_prefix _ _

theorem rim_eq {d} (hd : mosaicCaller x a = some d) : rim x a = d.disk.boundary := by simp [rim, hd]

theorem caller_of_rim {v : ℕ} (h : v ∈ rim x a) : ∃ d, mosaicCaller x a = some d ∧ v ∈ d.disk.boundary := by
  cases hd : mosaicCaller x a with
  | none => simp [rim, hd] at h
  | some d => exact ⟨d, rfl, rim_eq hd ▸ h⟩

theorem dart_of_rim {v : ℕ} (h : v ∈ rim x a) {d} (hd : sideNumber d = v) : d ∈ nameDarts x a := by
  obtain ⟨c, hc, hv⟩ := caller_of_rim h
  obtain ⟨d', h1, h2⟩ := P1647.slot_of hv
  rw [nameDarts_eq hc]
  rwa [P656.sideNumber_injective (h2.trans hd.symm)] at h1

/-- A slot which is new at a state of `n` is on no rim above `n`. -/
theorem not_above {l : ℕ} {z} (hz : mosaicState x n l = some z) {d} (hd : d ∈ range z.disk.dart) {v : ℕ} (hdv : sideNumber d = v)
    (hv : v ∉ z.disk.boundary) (ha : v ∈ rim x a) (h : Under a n) {c'} (hc' : mosaicCaller x n = some c') : False := by
  obtain ⟨c, hc, hm⟩ := caller_of_rim ha
  have h0 : OldBoundary c.disk.boundary c.disk := by
    obtain ⟨w, hw, he⟩ := P1648.zero_state hc
    have := old_at_self (P1118.state_fit hw).injective
    rwa [he] at this
  exact hv (P1647.old_mem (P1648.old_run hc' (P1648.old_down hc h0 h hc') hz) hm ⟨d, hd, hdv⟩)

theorem roots_disjoint {c} (hc : mosaicCaller x n = some c) : Disjoint (nameDarts x []) (nameDarts x [0]) := by
  obtain ⟨pair, hp⟩ := cut_of hc
  rw [(root_darts hp).1, (root_darts hp).2]
  exact (P874.central_split x hp).1

/-- **A new slot of `n` on another rim** belongs to a caller strictly below `n`. -/
theorem strictly {q : MosaicRequests} (A : Adm x P q m) (hn : Occurs q n) {b : S12.Address} (hb : Occurs q b) (hab : a <+: b)
    {l : ℕ} {z} (hz : mosaicState x n l = some z) {d} (hd : d ∈ range z.disk.dart) {v : ℕ} (hdv : sideNumber d = v)
    (hv : v ∉ z.disk.boundary) (ha : v ∈ rim x a) : ∃ s, Under (child n s) a := by
  obtain ⟨c', hc'⟩ : ∃ c', mosaicCaller x n = some c' := by
    cases h : mosaicCaller x n with
    | none => simp [mosaicState, h] at hz
    | some c => exact ⟨c, rfl⟩
  have no := not_above hz hd hdv hv ha (hc' := hc')
  have h1 : d ∈ nameDarts x n := st_sub hc' l ⟨z, hz, hd⟩
  have h2 := dart_of_rim ha hdv
  obtain ⟨c, hc, -⟩ := caller_of_rim ha
  by_cases h0 : a = []
  · subst h0
    rcases under_root n with h | h
    · exact (no h).elim
    · exact (Set.disjoint_left.1 (roots_disjoint hc') h2 ((under_some h hc').choose_spec.2 h1)).elim
  rcases nest A.unique hn (hb.up (under_of_prefix hab h0)) hc' hc with h | h | h
  · rcases under_strict h with rfl | h
    · exact (no .refl).elim
    · exact h
  · exact (no h).elim
  · exact (Set.disjoint_left.1 h h1 h2).elim

theorem alive_of {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) : Alive x n := by
  refine ⟨?_, (Nat.zero_le l).trans_lt (List.getElem?_eq_some_iff.1 he).1⟩
  cases h : mosaicCaller x n with
  | none => simp [mosaicTrace, h] at he
  | some c => exact ⟨c, rfl⟩

theorem lies_of {d} (h : d ∈ nameDarts x n) {v} (hd : sideNumber d = v) : Lies x n v := ⟨d, h, hd⟩

theorem rim_mem {p v : ℕ} (h : Rim x n p v) : v ∈ rim x n := by
  obtain ⟨c, hc, h⟩ := h
  rw [rim_eq hc]; exact List.mem_of_getElem? h

/-- **First rim of a slot on a state of `n`**: a child of `n` which is born later. -/
theorem child_of_state (H : Alive x n) {l : ℕ} {v : ℕ} (hv : Bd x n l v) (ha : v ∈ rim x a) (hoff : ∀ a', a' <+: a → a' ≠ a → v ∉ rim x a')
    {s : ℕ} (hs : Under (child n s) a) : a = child n s ∧ l ≤ birthStep x n s ∧ Bd x n (birthStep x n s) v := by
  obtain ⟨c, hc, hm⟩ := caller_of_rim ha
  obtain ⟨d', hd', hsub⟩ := under_some hs hc
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hm
  have hL : Lies x (child n s) v := ⟨d, hsub (by rwa [nameDarts_eq hc]), h2⟩
  obtain ⟨e, he, h3, -⟩ := child_rel H ⟨d', hd'⟩
  have hl : l ≤ birthStep x n s := not_lt.1 fun h => (h3 v hL).2 l h hv
  obtain ⟨h4, p, h5⟩ := (h3 v hL).1 l hl hv
  refine ⟨?_, hl, h4⟩
  by_contra hne
  exact hoff _ (prefix_of_under hs) (fun h => hne h.symm) (rim_mem h5)

/-- **First rim of an inner slot of a ring**: the disk behind the ring. -/
theorem child_of_ring {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) {v : ℕ} (hv : v ∈ e.child.boundary) (ha : v ∈ rim x a)
    (hoff : ∀ a', a' <+: a → a' ≠ a → v ∉ rim x a') {s : ℕ} (hs : Under (child n s) a) :
    ∃ d, mosaicCaller x a = some d ∧ d.disk = e.child := by
  obtain ⟨c, hc, hm⟩ := caller_of_rim ha
  obtain ⟨d', hd', hsub⟩ := under_some hs hc
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hm
  obtain ⟨d2, h3, h4⟩ := P1647.slot_of hv
  obtain rfl := P656.sideNumber_injective (h2.trans h4.symm)
  obtain ⟨e', c', hc', he', hdisk, h5, h6, -⟩ := birth_data hd'
  have hl : birthStep x n s = l := by
    by_contra hne
    exact Set.disjoint_left.1 (at_disj hc' hne) (h6 (h5 ▸ hsub (by rwa [nameDarts_eq hc]))) (child_at hc' he h3)
  rw [hl, he] at he'
  cases he'
  have : a = child n s := by
    by_contra hne
    exact hoff _ (prefix_of_under hs) (fun h => hne h.symm) (by rw [rim_eq hd', hdisk]; exact hv)
  subst this
  exact ⟨d', hd', hdisk⟩

/-! ### The central ring -/

/-- First rim of a slot of the blue root. -/
theorem first_blue {v : ℕ} (ha : v ∈ rim x []) (hoff : ∀ a', a' <+: a → a' ≠ a → v ∉ rim x a') : a = [] := by
  by_contra h
  exact hoff [] List.nil_prefix (Ne.symm h) ha

/-- First rim of a slot of the red root. -/
theorem first_red {v : ℕ} (h0 : v ∈ rim x [0]) (ha : v ∈ rim x a) (hoff : ∀ a', a' <+: a → a' ≠ a → v ∉ rim x a') : a = [0] := by
  obtain ⟨c, hc, hm⟩ := caller_of_rim h0
  obtain ⟨d, -, h2⟩ := P1647.slot_of hm
  have k0 := dart_of_rim h0 h2
  have ka := dart_of_rim ha h2
  obtain ⟨c', hc', -⟩ := caller_of_rim ha
  rcases under_root a with h | h
  · exact (Set.disjoint_left.1 (roots_disjoint hc) ((under_some h hc').choose_spec.2 ka) k0).elim
  · by_contra hne
    exact hoff _ (prefix_of_under h) (Ne.symm hne) h0

/-! ### Source and consumer of a row -/

variable {c : FiniteChartCode} {q : Row}

/-- The two occurrences of the slot of a row. -/
theorem row_slot (hq : q.In c) (hx : c.Realized x P m) :
    (slot c q x P m, (wit c q x P m).1.2) ∈ chartInterface x P c.key.requests m q.source ∧
    (∃ b, (slot c q x P m, b) ∈ chartInterface x P c.key.requests m q.consumer) ∧
    q.source.2.1 = true ∧ (q.source.2.2 = 0 ∨ q.source.2.2 = 1) ∧ q.consumer.2.1 = false := by
  obtain ⟨g, -, hs, ht, -⟩ := row_origin hq hx
  have h := wit_mem hq hx
  unfold pairs at h
  obtain ⟨u, h1, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨w, h3, h4⟩ := List.mem_map.1 h2
  obtain ⟨h5, h6⟩ := List.mem_filter.1 h3
  have h6 : w.1 = u.1 := of_decide_eq_true h6
  refine ⟨?_, ⟨w.2, ?_⟩, (port_kind hs).1, (port_kind hs).2, (port_kind ht).1⟩
  · simp only [slot, ← h4]; exact h1
  · simp only [slot, ← h4, ← h6]; exact h5

/-- The request which consumes a row has a caller. -/
theorem consumer_req (hq : q.In c) (hx : c.Realized x P m) :
    ∃ r, (reqs c)[q.consumer.1]? = some r ∧ ¬ IsCentral r ∧ r.address = q.address c := by
  obtain ⟨-, ⟨b, h⟩, -, -, hk⟩ := row_slot hq hx
  cases hr : (reqs c)[q.consumer.1]? with
  | none =>
    unfold chartInterface at h
    rw [pieces_get, pieceAt, show (mosaicRequests c.key.requests)[q.consumer.1]? = none from hr] at h
    simp at h
  | some r =>
    refine ⟨r, rfl, ?_, by simp [Row.address, hr]⟩
    rintro ⟨t, u, rfl⟩
    unfold chartInterface at h
    rw [pieces_get, pieceAt, show (mosaicRequests c.key.requests)[q.consumer.1]? = some (.central t u) from hr, hk] at h
    simp [MosaicPiece.inputs, request_eq] at h

theorem source_req (hq : q.In c) (hx : c.Realized x P m) : ∃ r, (reqs c)[q.source.1]? = some r := by
  obtain ⟨h, -⟩ := row_slot hq hx
  cases hr : (reqs c)[q.source.1]? with
  | none =>
    unfold chartInterface at h
    rw [pieces_get, pieceAt, show (mosaicRequests c.key.requests)[q.source.1]? = none from hr] at h
    simp at h
  | some r => exact ⟨r, rfl⟩

end CriticalFK.P1804
