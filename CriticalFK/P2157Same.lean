import CriticalFK.P2157Shape
import CriticalFK.P881Base
import CriticalFK.P1302Numer

/-! P2157: retained pieces have equal fillings in x and y, since the exchanged place belongs to a piece which is in no group. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2157
open I01 P1302 P1598 S03 P873 P872 P865
open P2119 (Fine Pair Near full got site nodeOf getDisk codes_length got_put_ne)

variable {c : FiniteChartCode} {x y : PalmSample} {P : ℝ} {m : MosaicMarks} {N : ℕ}

/-- Two charts with the same steps, places and lists, and the same fillings but one. -/
structure Two (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x y : PalmSample) : Prop where
  good : P2119.Good c P m x
  good' : P2119.Good c P m y
  pair : Pair c P m N x y
  near : Near c P m N x y

theorem node_eq {a : S12.Address} (ha : a ∈ callers c) : nodeOf c (full c P m N x) a = P1596.codeAt c x P m a := by
  have hl := List.idxOf_lt_length_iff.2 ha
  change (((callers c).map fun a => P1596.codeAt c x P m a)[(callers c).idxOf a]?).join = _
  rw [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem_idxOf]; rfl

theorem got_step (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a)
    (hn : t ∉ entered c x a) {e} (he : (mosaicTrace x a)[t]? = some e) : got c (a, some t) (full c P m N x) = some e.child.filling := by
  obtain ⟨d, hd⟩ := G.caller ha
  unfold got
  dsimp only
  rw [node_eq ha, P1596.codeAt, hd, Option.map_some, Option.bind_some]
  unfold getDisk
  dsimp only
  rw [ite_eq_right (show ¬ t ∈ (codeOf x.2.1 d (stopStep c x P m a) (entered c x a) _ _).entered from hn), code_steps hd, ite_eq_left ht, he]
  simp [codeItem, hn]

theorem got_rest (G : St c P m x) {a : S12.Address} (ha : a ∈ callers c) : got c (a, none) (full c P m N x) = some (restOf c x P m a) := by
  obtain ⟨d, hd⟩ := G.caller ha
  unfold got restOf
  dsimp only
  rw [node_eq ha, P1596.codeAt, hd]; rfl

/-- The place of a nuisance entry lies in a piece which is in no group. -/
theorem site_piece (G : St c P m x) {i : ℕ} {a : S12.Address} {o : Option ℕ} (h : site c P m x i = some (a, o)) :
    (∀ g ∈ c.groups, i.unpair.1 ∉ g) ∧ ((o = none ∧ ∃ t, (rq c)[i.unpair.1]? = some (.terminal a t)) ∨
      ∃ t u v, o = some t ∧ (rq c)[i.unpair.1]? = some (.sweep a u v) ∧ (pc c x P m i.unpair.1 (.sweep a u v)).first ≤ t ∧
        t < (pc c x P m i.unpair.1 (.sweep a u v)).last) := by
  unfold site at h
  by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left hg] at h; cases h
  rw [ite_eq_right hg] at h
  refine ⟨fun g hg' hi => hg ⟨g, hg', hi⟩, ?_⟩
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, hr⟩ : ∃ r, (rq c)[i.unpair.1]? = some r := by
    cases hr : (rq c)[i.unpair.1]? with
    | some r => exact ⟨r, rfl⟩
    | none => rw [P865.pieces_get, P865.pieceAt, hr] at hp; cases hp
  rw [pc_get hr] at hp
  obtain rfl := Option.some.inj hp
  rw [pc_request] at h
  cases r with
  | terminal b t =>
    dsimp only at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, t, hr⟩
  | sweep b u v =>
    dsimp only at h
    obtain ⟨k, hk, h⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hk := List.mem_range.1 (List.mem_mergeSort.1 (List.mem_of_getElem? hk))
    obtain ⟨h1, h2, -⟩ := sweep_facts G.real.1 (pc_mem hr) (by rw [pc_request]; rfl)
    rw [h2] at hk
    exact .inr ⟨_, u, v, rfl, hr, by omega, by omega⟩
  | _ => cases h

/-- The sweep of a retained row lies in a group. -/
theorem sweep_group (hx : c.Realized x P m) (i : Fin c.key.schema.sweeps) (h : c.sweepRetained i.val) : ∃ g ∈ c.groups, sI c i ∈ g := by
  obtain ⟨b, hb⟩ := h
  have h := mem_layout hb
  have hrows := congrArg FiniteChartCode.rows hx.2
  have hb : c.rows[b] ∈ (finiteChartCode x P c.key.requests m c.groups).rows := hrows.symm ▸ (List.getElem_mem _ : c.rows[b] ∈ c.rows)
  obtain ⟨g, hg', hg⟩ := List.mem_map.mp hb
  rw [← hg, List.mem_dedup, List.mem_append] at h
  refine ⟨g, hg', ?_⟩
  rcases h with h | h
  · obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp h
    unfold pieceRows at hq
    split at hq
    next r hr =>
      have h2 : r.isSweep = true ∧ i.val = sweepRank (rq c) j := by
        simp only [List.mem_append] at hq
        rcases hq with (hq | hq) | hq <;> split_ifs at hq with h1 <;> simp at hq
        exact ⟨h1, hq⟩
      have := P881.rank_inj MosaicRequest.isSweep (rq c) (s_spec i).1 (s_spec i).2.1 hr h2.1 ((s_spec i).2.2.1.trans h2.2)
      rwa [this]
    next => simp at hq
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    simp at h

namespace Two
variable (F : Two c P m N x y)
include F

theorem left : St c P m x := st_of F.good
theorem right : St c P m y := st_of F.good'

theorem got_eq {s : P2119.Site} (h : ∀ i, site c P m x i ≠ some s) : got c s (full c P m N y) = got c s (full c P m N x) := by
  rcases F.near with h1 | ⟨i, s', K, h1, -, h2⟩
  · rw [h1]
  · rw [h2]
    exact got_put_ne (codes_length ..) fun e => h i (e ▸ h1)

theorem ends {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).first = (pc c x P m i r).first ∧ (pc c y P m i r).last = (pc c x P m i r).last :=
  ⟨(F.pair.place i r hi).1, (F.pair.place i r hi).2.1⟩

theorem step {a : S12.Address} (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) {e e'} (he : (mosaicTrace x a)[t]? = some e)
    (he' : (mosaicTrace y a)[t]? = some e') : e'.step = e.step := F.pair.same a ha t ht e e' he he'

/-- No exchanged place in a retained sweep. -/
theorem kept_place (i : Fin c.key.schema.sweeps) (hr : c.sweepRetained i.val) {t : ℕ} (h1 : (sw c x P m i).first ≤ t) (h2 : t < (sw c x P m i).last)
    (j : ℕ) : site c P m x j ≠ some ((sR c i).address, some t) := by
  intro h
  obtain ⟨hg, ⟨h3, -⟩ | ⟨t', u, v, h3, h4, h5, h6⟩⟩ := site_piece F.left h
  · cases h3
  cases h3
  obtain ⟨g, g1, g2⟩ := sweep_group F.left.real i hr
  have hne : sI c i ≠ j.unpair.1 := fun e => hg g g1 (e ▸ g2)
  have := sweeps_apart (p := sw c x P m i) (q := pc c x P m _ _) (by rw [sw_request]; exact (s_spec i).2.1) (by rw [pc_request]; rfl)
    (F.left.adm.separate _ _ _ _ (s_spec i).1 h4 hne) (by rw [sw_request, pc_request]; rfl)
  omega

theorem kept_last {q : ℕ} (hk : termKept c q) {a t} (hq : (rq c)[q]? = some (.terminal a t)) (j : ℕ) : site c P m x j ≠ some (a, none) := by
  intro h
  obtain ⟨hg, ⟨-, t', h3⟩ | ⟨t', u, v, h3, -⟩⟩ := site_piece F.left h
  swap
  · cases h3
  obtain ⟨b, hb⟩ := hk
  obtain ⟨g, g1, g2⟩ := (P1118.terminal_group F.left.real (P1118.layout_terminal hb)).1
  have hne : q ≠ j.unpair.1 := fun e => hg g (List.mem_of_getElem? g1) (e ▸ g2)
  have := F.left.adm.separate _ _ _ _ hq h3 hne
  unfold MosaicPiece.Separate at this
  rw [pc_request, pc_request] at this
  exact this rfl

/-- **Retained last disks.** -/
theorem disk {q : ℕ} (hk : termKept c q) : termDisk c y P m q = termDisk c x P m q := by
  obtain ⟨a, t, hq⟩ := kept_terminal F.left.real hk
  obtain ⟨ha, h1, -⟩ := F.left.rest_terminal hq
  obtain ⟨-, h1', -⟩ := F.right.rest_terminal hq
  have h := F.got_eq (F.kept_last hk hq)
  rw [got_rest F.right ha, got_rest F.left ha] at h
  rw [← h1, ← h1', Option.some.inj h]

/-- The steps of the sweeps, and the fillings of the retained ones. -/
theorem item (i : Fin c.key.schema.sweeps) (k : ℕ) : ((sweepItems c y P m i)[k]?).map Prod.fst = ((sweepItems c x P m i)[k]?).map Prod.fst ∧
    (c.sweepRetained i.val → (sweepItems c y P m i)[k]? = (sweepItems c x P m i)[k]?) := by
  obtain ⟨h1, h2⟩ := F.ends (s_spec i).1
  change (sw c y P m i).first = (sw c x P m i).first at h1
  change (sw c y P m i).last = (sw c x P m i).last at h2
  obtain ⟨g1, g2, g3, ha⟩ := F.left.sweep_data i
  obtain ⟨-, g2', g3', -⟩ := F.right.sweep_data i
  by_cases hk : k < (sw c x P m i).last - (sw c x P m i).first
  · have s1 : InSweep c x P m (sR c i).address ((sw c x P m i).first + k) i := ⟨rfl, by omega, by omega⟩
    have s2 : InSweep c y P m (sR c i).address ((sw c x P m i).first + k) i := ⟨rfl, by omega, by omega⟩
    have e1 := F.left.sweep_item s1
    have e2 := F.right.sweep_item s2
    rw [Nat.add_sub_cancel_left] at e1
    rw [h1, Nat.add_sub_cancel_left] at e2
    have n1 := F.left.not_entered s1
    have n2 := F.right.not_entered s2
    have t1 : (sw c x P m i).first + k < stopStep c x P m (sR c i).address := by omega
    have t2 : (sw c x P m i).first + k < stopStep c y P m (sR c i).address := by omega
    obtain ⟨e, he⟩ := F.left.step_get ha t1
    obtain ⟨e', he'⟩ := F.right.step_get ha t2
    have hs := F.step ha t1 he he'
    rw [e1, e2, stepAt_eq he, stepAt_eq he']
    refine ⟨congrArg some hs, fun hr => ?_⟩
    have h := F.got_eq (F.kept_place i hr s1.2.1 s1.2.2)
    rw [got_step F.right ha t2 n2 he', got_step F.left ha t1 n1 he] at h
    unfold codeItem
    rw [ite_eq_right n1, ite_eq_right n2, hs, Option.some.inj h]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact ⟨rfl, fun _ => rfl⟩

theorem kept_sweep (i : ℕ) (hr : c.sweepRetained i) : actualSweep y P c.key.requests m i = actualSweep x P c.key.requests m i := by
  by_cases h : i < c.key.schema.sweeps
  · rw [actual_items, actual_items, List.ext_getElem? fun k => (F.item ⟨i, h⟩ k).2 hr]
  · rw [P1921.no_sweep x h, P1921.no_sweep y h]

theorem moves (i : ℕ) : (actualSweep y P c.key.requests m i).map Prod.fst = (actualSweep x P c.key.requests m i).map Prod.fst := by
  by_cases h : i < c.key.schema.sweeps
  · have h1 : (sweepItems c y P m i).map Prod.fst = (sweepItems c x P m i).map Prod.fst := List.ext_getElem? fun k => by
      rw [List.getElem?_map, List.getElem?_map]; exact (F.item ⟨i, h⟩ k).1
    have h2 := congrArg (List.map S08.forgetStep) h1
    rw [List.map_map, List.map_map] at h2
    rw [actual_items, actual_items, List.map_map, List.map_map]; exact h2
  · rw [P1921.no_sweep x h, P1921.no_sweep y h]

end Two
end CriticalFK.P2157
