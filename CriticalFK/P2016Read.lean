import CriticalFK.P2016Defs
import CriticalFK.P1987Plan
import CriticalFK.P1984Read
import CriticalFK.P1736

/-! P2016, copy for the `Scene` without `IsProper` of: P2095 (`P1987.Gap8`): the steps, sweeps and last disks of the twin y, read off the blueprint. The code of y need not be c, but it has the
key of c, and the lemmas on whole charts read only the key: so they are used for the code of y. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2016.T2095
open I01 P1402 P1893 P1987
open P1302 (callers childStep entered stopStep codeOf)
open P1752 (pieceOf durOf outerOf sweepSet)
open P1598 (rq pc sI sR sw s_spec cI cR sl c_spec stepAt codeItem sweepItems restOf termDisk InSweep)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} {k' : RawChartKey c} {B : Blueprint} {W : Views}
  {a : S12.Address} {t u : MosaicTime} {j : ℕ}

theorem st_y (D : Draft c P' m' y) : P1921.St (codeAt c P' m' y) P' m' y := P1921.st_of ⟨⟨D.1, rfl⟩, D.2.2.1⟩

variable (S : Scene c P m x P' k' m' B W y) (E : Echo c P m x P' k' m' y) (D : Draft c P' m' y)

section
include S
theorem st_x : P1921.St c P m x := P1921.st_of (S.chart.whole S.code)

theorem ent_eq (a : S12.Address) : enteredOf c B a = entered c y a := by
  unfold enteredOf entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · obtain ⟨d, -, h1, -⟩ := S.plays.2 b hb
    exact (h1 h.1 h.2.1).symm
  · rfl

include E
theorem len_eq (ha : a ∈ callers c) : (B.sheet a).steps.length = stopStep c y P' m' a := (S.drawn.length a ha).trans (E.stop a ha).symm

omit E in
/-- **The steps of y.** -/
theorem step_y (ha : a ∈ callers c) {n : ℕ} (hn : n < (B.sheet a).steps.length) :
    ∃ e, (mosaicTrace y a)[n]? = some e ∧ (B.sheet a).steps[n]? = some (codeItem (entered c y a) n e) := by
  obtain ⟨d, hd, -, -, -, hc, -⟩ := S.plays.2 a ha
  have h := congrArg (fun o => o.steps[n]?) hc
  dsimp only at h
  rw [P1598.code_steps hd, ite_eq_left hn, ent_eq S] at h
  cases he : (mosaicTrace y a)[n]? with
  | none => rw [he, List.getElem?_eq_getElem hn] at h; cases h
  | some e => rw [he] at h; exact ⟨e, rfl, h.symm⟩

theorem rest_y (ha : a ∈ callers c) : restOf c y P' m' a = (B.sheet a).rest := by
  obtain ⟨d, hd, -, -, -, hc, -⟩ := S.plays.2 a ha
  have h := congrArg (fun o => o.rest) hc
  dsimp only at h
  rw [len_eq S E ha] at h
  unfold restOf
  rw [hd, Option.map_some, Option.getD_some, ← h]
  rfl

/-- The places of a sweep of y. -/
theorem sweep_ends (hj : (rq c)[j]? = some (.sweep a t u)) : (pc c y P' m' j (.sweep a t u)).first = placeOf c P m x k' a (stp c P m x a t) ∧
    (pc c y P' m' j (.sweep a t u)).last = placeOf c P m x k' a (stp c P m x a t) + durOf c k' j := by
  have hm := List.mem_of_getElem? hj
  have ha : a ∈ callers c := by
    have := P1302.address_caller (P1598.pc_mem (x := x) (P := P) (m := m) hj)
    rwa [P1598.pc_request] at this
  have h1 := E.cut a ha t (.sweep_first hm)
  have h2 := E.cut a ha u (.sweep_last hm)
  have h3 := place_sweep (st_x S) hj rfl k'
  have h4 : wide c k' j = durOf c k' j := ite_eq_left (P1752.mem_sweepSet.2 ⟨_, hj, rfl⟩)
  rw [h4] at h3
  exact ⟨h1, h2.trans h3⟩

include D
/-- **The items of a sweep of y.** -/
theorem items_y (i : Fin c.key.schema.sweeps) : ∃ a t u, (rq c)[sI c i]? = some (.sweep a t u) ∧ a ∈ callers c ∧
    sweepItems c y P' m' i = ((B.sheet a).steps.drop (placeOf c P m x k' a (stp c P m x a t))).take (durOf c k' (sI c i)) := by
  have G := st_y D
  obtain ⟨h1, h2, h3, -⟩ := s_spec i
  obtain ⟨g1, g2, g3, g4⟩ := G.sweep_data i
  obtain ⟨a, t, u, hr⟩ : ∃ a t u, sR c i = .sweep a t u := by
    generalize sR c i = r at h2
    cases r <;> simp [MosaicRequest.isSweep] at h2
    exact ⟨_, _, _, rfl⟩
  have hR : sR (codeAt c P' m' y) i = .sweep a t u := hr
  have hsw : sw (codeAt c P' m' y) y P' m' i = pc c y P' m' (sI c i) (.sweep a t u) := by rw [← hr]; rfl
  rw [hr] at h1
  obtain ⟨e1, e2⟩ := sweep_ends S E h1
  rw [hR] at g2 g4
  rw [hsw, e1, e2] at g3
  rw [hsw, e2] at g2
  have ha : a ∈ callers c := g4
  have hl := len_eq S E ha
  have g2 : placeOf c P m x k' a (stp c P m x a t) + durOf c k' (sI c i) ≤ stopStep c y P' m' a := g2
  refine ⟨a, t, u, h1, ha, ?_⟩
  change sweepItems (codeAt c P' m' y) y P' m' i = _
  refine List.ext_getElem? fun n => ?_
  by_cases hn : n < durOf c k' (sI c i)
  · have hs : InSweep (codeAt c P' m' y) y P' m' a (placeOf c P m x k' a (stp c P m x a t) + n) i :=
      ⟨by rw [hR]; rfl, by rw [hsw, e1]; omega, by rw [hsw, e2]; omega⟩
    have q := G.sweep_item hs
    rw [hsw, e1, Nat.add_sub_cancel_left] at q
    rw [q, List.getElem?_take, ite_eq_left hn, List.getElem?_drop]
    obtain ⟨e, h4, h5⟩ := step_y S ha (n := placeOf c P m x k' a (stp c P m x a t) + n) (by omega)
    rw [h5, P1598.stepAt_eq h4]; rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]

/-- **The words of the sweeps.** -/
theorem word_y {i : ℕ} (hi : i < c.key.schema.sweeps) : (actualSweep y P' c.key.requests m' i).map Prod.fst = keyWord c k' i := by
  obtain ⟨a, t, u, h1, -, h2⟩ := items_y S E D ⟨i, hi⟩
  have h3 := S.drawn.word _ a t u h1
  have h4 : sweepRank (rq c) (sI c ⟨i, hi⟩) = i := (s_spec ⟨i, hi⟩).2.2.1
  rw [show sweepRank (P1751.requests c) (sI c ⟨i, hi⟩) = i from h4] at h3
  rw [P1598.actual_items, List.map_map]
  change (sweepItems c y P' m' i).map _ = _
  rw [show sweepItems c y P' m' i = _ from h2, ← h3]; rfl

theorem kept_y (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length) :
    actualSweep y P' c.key.requests m' (compiledLayout c b).sweeps[i] = List.ofFn ((k'.1 b).1.1.1.2 i) := by
  have hi : (compiledLayout c b).sweeps[i] < c.key.schema.sweeps := P1116.layout_sweep_lt (st_x S).real b (List.getElem_mem _)
  obtain ⟨a, t, u, h1, -, h2⟩ := items_y S E D ⟨_, hi⟩
  have h4 : sweepRank (rq c) (sI c ⟨_, hi⟩) = (compiledLayout c b).sweeps[i] := (s_spec ⟨_, hi⟩).2.2.1
  have h3 := S.drawn.kept _ a t u h1 b i h4.symm
  rw [P1598.actual_items, show sweepItems c y P' m' (compiledLayout c b).sweeps[i] = _ from h2, h3, List.map_ofFn]
  congr 1
  funext q
  exact Prod.ext (S.sound.deco b i q).1 rfl

/-- **The disks of the terminals.** -/
theorem disk_y (b : Fin c.blocks) (i : Fin (compiledLayout c b).terminals.length) : termDisk c y P' m' (compiledLayout c b).terminals[i] = (k'.1 b).2 i := by
  obtain ⟨a, t, hq⟩ := P1598.kept_terminal (st_x S).real ⟨b, List.getElem_mem i.isLt⟩
  obtain ⟨ha, h1, -⟩ := (st_y D).rest_terminal (q := (compiledLayout c b).terminals[i]) (a := a) (t := t) hq
  rw [← S.drawn.rest _ a t hq b i rfl, ← rest_y S E ha]
  exact h1.symm
end
end CriticalFK.P2016.T2095
