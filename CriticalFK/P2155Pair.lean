import CriticalFK.P2155Own
import CriticalFK.P2155Cover

/-! P2155: x is a realized chart of a `Shut` code and y a map with the same steps (`Pair`), one filling exchanged at the place of a nuisance entry.
First part: the exchanged place lies in a sweep or is a rest, so a step outside of the sweeps has the same filling; what the pieces of y read. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2155
open I01 S03 P873 P872 P865 P2119 P564
open P1302 (callers childStep entered stopStep)
open P1598 (rq pc pc_request pc_mem mem_pc)
open P1983 (address_mem)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {N : ℕ} {x y : PalmSample}

/-- The hypotheses of `P2119.Gap2` which are used. -/
structure Two (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x y : PalmSample) : Prop where
  real : c.Realized x P m
  shut : Shut c
  seeds : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1
  pair : Pair c P m N x y
  ex : ∃ i s G, Exchanged c P m N x y i s G

theorem node_full (w : PalmSample) {a : S12.Address} (ha : a ∈ callers c) : nodeOf c (full c P m N w) a = P1596.codeAt c w P m a := by
  have h : (callers c)[(callers c).idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 ha), List.getElem_idxOf]
  unfold nodeOf full P1302.chartCode
  dsimp only
  rw [List.getElem?_map, h]; rfl

/-- The filling in the code of a step which is not entered. -/
theorem got_step (w : PalmSample) {a : S12.Address} (ha : a ∈ callers c) {l : ℕ} (hl : l < stopStep c w P m a) (hn : l ∉ entered c w a) {e}
    (he : (mosaicTrace w a)[l]? = some e) : got c (a, some l) (full c P m N w) = some e.child.filling := by
  obtain ⟨d, hd⟩ := P1118.caller_of_trace he
  unfold got
  dsimp only
  rw [node_full w ha]
  unfold P1596.codeAt
  rw [hd]
  simp only [Option.map_some, Option.bind_some, getDisk]
  rw [ite_eq_right (by exact hn), P1598.code_steps hd, ite_eq_left hl, he]
  simp [P1598.codeItem, hn]

namespace Two
variable (T : Two c P m N x y)
include T

theorem x_term : Term c P m x := ⟨adm_of T.real.1, T.shut.2.1⟩

theorem first {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).first = (pc c x P m i r).first := (T.pair.place i r hi).1
theorem last {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).last = (pc c x P m i r).last := (T.pair.place i r hi).2.1
theorem outer0 {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).outerStart = (pc c x P m i r).outerStart := (T.pair.place i r hi).2.2.1
theorem outer1 {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).outerStop = (pc c x P m i r).outerStop := (T.pair.place i r hi).2.2.2

theorem entered_eq (a : S12.Address) : entered c y a = entered c x a := by
  unfold entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · exact T.pair.kin.born b hb h.1 h.2.1
  · rfl

/-- The exchanged place is a rest or lies in a sweep. -/
theorem place_sweep {i : ℕ} {a : S12.Address} {l : ℕ} (h : site c P m x i = some (a, some l)) :
    ∃ j t u, (rq c)[j]? = some (.sweep a t u) ∧ (pc c x P m j (.sweep a t u)).first ≤ l ∧ l < (pc c x P m j (.sweep a t u)).last := by
  unfold site at h
  split at h
  · cases h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  rw [pieces_get, pieceAt] at hp
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hp
  rw [request_eq] at h
  cases r with
  | sweep b t u =>
    dsimp only at h
    obtain ⟨s, hs, h⟩ := Option.map_eq_some_iff.1 h
    have hs := List.mem_range.1 ((List.mergeSort_perm _ _).mem_iff.1 (List.mem_of_getElem? hs))
    cases h
    refine ⟨_, t, u, hr, Nat.le_add_right _ _, ?_⟩
    have hv : (pc c x P m i.unpair.1 (.sweep a t u)).events.length =
      (pc c x P m i.unpair.1 (.sweep a t u)).last - (pc c x P m i.unpair.1 (.sweep a t u)).first := (T.x_term.adm.valid _ _ hr).2.2.2.2.2.2
    have hs : s < (pc c x P m i.unpair.1 (.sweep a t u)).events.length := hs
    change (pc c x P m i.unpair.1 (.sweep a t u)).first + s < _
    omega
  | terminal b t =>
    dsimp only at h
    split_ifs at h
    cases h
  | _ => cases h

/-- A step which is not entered and lies in no sweep has the same filling in y. -/
theorem same_fill {a : S12.Address} (ha : a ∈ callers c) {l : ℕ} (hl : l < stopStep c x P m a)
    (hs : ∀ i r, (rq c)[i]? = some r → r.address = a → r.isSweep = true → ¬ ((pc c x P m i r).first ≤ l ∧ l < (pc c x P m i r).last))
    (hn : l ∉ entered c x a) {e e'} (he : (mosaicTrace x a)[l]? = some e) (he' : (mosaicTrace y a)[l]? = some e') :
    e'.child.filling = e.child.filling := by
  obtain ⟨i, s, G, h1, -, h3⟩ := T.ex
  have g1 := got_step (N := N) x ha hl hn he
  have g2 := got_step (N := N) y ha (by rw [T.pair.stop a ha]; exact hl) (by rw [T.entered_eq]; exact hn) he'
  rw [h3, got_put_ne (codes_length c P m N x), g1] at g2
  · exact (Option.some.inj g2).symm
  · rintro rfl
    obtain ⟨j, t, u, hj, k1, k2⟩ := T.place_sweep h1
    exact hs j _ hj rfl rfl ⟨k1, k2⟩

theorem stop_eq {j a t} (hj : (rq c)[j]? = some (.terminal a t)) : stopStep c x P m a = (pc c y P m j (.terminal a t)).first := by
  rw [T.first hj]; exact T.x_term.stop_terminal hj

/-- The steps before the terminal in both maps. -/
theorem events {a : S12.Address} (ha : a ∈ callers c) {l : ℕ} (hl : l < stopStep c x P m a) :
    ∃ e e', (mosaicTrace x a)[l]? = some e ∧ (mosaicTrace y a)[l]? = some e' ∧ e'.step = e.step := by
  obtain ⟨e, e', h1, h2, -⟩ := T.pair.kin.step a ha l hl
  exact ⟨e, e', h1, h2, T.pair.same a ha l hl e e' h1 h2⟩

theorem caller_y {a : S12.Address} (ha : a ∈ callers c) : ∃ d, mosaicCaller y a = some d := T.pair.kin.right.caller a ha

theorem stop_le {a : S12.Address} (ha : a ∈ callers c) : stopStep c x P m a ≤ (mosaicTrace y a).length := by
  by_contra h
  obtain ⟨-, e', -, h2, -⟩ := T.events ha (not_le.1 h)
  exact absurd (List.getElem?_eq_some_iff.1 h2).1 (lt_irrefl _)

theorem state_y {a : S12.Address} (ha : a ∈ callers c) {l : ℕ} (hl : l ≤ stopStep c x P m a) : (mosaicState y a l).isSome = true := by
  obtain ⟨d, hd⟩ := T.caller_y ha
  exact state_some hd (hl.trans (T.stop_le ha))

theorem live {a : S12.Address} (ha : a ∈ callers c) : Live y a := by
  obtain ⟨φ, hφ⟩ := T.pair.kin.perm
  obtain ⟨d, hd⟩ := T.x_term.caller ha
  obtain ⟨d', hd'⟩ := T.caller_y ha
  have h := T.pair.kin.full a ha d hd
  rw [← List.length_map (f := φ), ← (T.pair.kin.img hφ ha hd hd').rim, P656.boundary_length] at h
  exact ⟨d', hd', h⟩

omit T in
/-- The last step of a piece is seen. -/
theorem last_le {i r} (hi : (rq c)[i]? = some r) : (pc c x P m i r).last ≤ stopStep c x P m r.address := by
  have h := P1302.last_le_stop (pc_mem (x := x) (P := P) (m := m) hi)
  rwa [pc_request] at h

/-- The jumps of y are designated at the same steps. -/
theorem jump_y {i r} (hi : (rq c)[i]? = some r) (hr : r.isJump = true) :
    designatedStep y P (rq c) m r.address i = some (pc c x P m i r).first := by
  cases h : designatedStep y P (rq c) m r.address i with
  | some l =>
    obtain ⟨e, -, h1, -⟩ := P1983.jump_of hi hr h
    rw [← T.first hi]; exact congrArg some h1.symm
  | none =>
    exfalso
    have h0 : (readMosaicPiece y P (rq c) m i r).last = 0 := by
      cases r <;> first | (cases hr; done) | skip
      all_goals
        simp only [designatedStep, hi, MosaicRequest.address, ite_true] at h
        simp only [readMosaicPiece, MosaicRequest.address, mosaicJump, h, bind, Option.bind_none]
    have h1 := T.last hi
    have h2 := (P1514.jump_first hr hi (T.x_term.adm.valid i r hi)).2
    have h2 : (pc c x P m i r).last = (pc c x P m i r).first + 1 := h2
    have h0 : (pc c y P m i r).last = 0 := h0
    omega

end Two
end CriticalFK.P2155
