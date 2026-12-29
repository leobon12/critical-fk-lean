import CriticalFK.P1984Fill
import CriticalFK.P1984Key
import CriticalFK.P1984Hide

/-! P1984: the map y shows the prescribed data: retained pieces as in x, nuisance data n. -/
noncomputable section
open Set
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item sl sw sR cR c_spec s_spec termDisk InSweep ringAt ringCentral slice_runs restOf ringRuns sweepItems)
open P1751 (NPart npMass npart FreeTerminal terminalAt)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {n : NPart c}

namespace Shown
variable (G : Game c P m x y (centralNew c P m x n) (itemNew c P m x n) (restNew c P m x n)) (K : Keep c P m x (centralNew c P m x n) (itemNew c P m x n))
  (Sy : P1921.St c P m y) (F : Fits c P m x n)
include G K Sy

/-- The slices have the same outer numbers. -/
theorem outer (j : Fin c.key.schema.chunks) : (sl c y P m j).outerStart = (sl c x P m j).outerStart ∧
    (sl c y P m j).outerStop = (sl c x P m j).outerStop := by
  have hi := (c_spec j).1
  have hc := (c_spec j).2.1
  by_cases hcut : P1752.isCut (cR c j) = true
  · obtain ⟨h1, h2, -⟩ := G.outer K hi hcut
    exact ⟨h1, h2⟩
  · obtain ⟨a, ε, hr⟩ : ∃ a ε, cR c j = .face a ε := by
      cases h : cR c j <;> rw [h] at hc hcut <;> simp_all [MosaicRequest.isChunk, P1752.isCut]
    have hj : (cR c j).isJump = true := by rw [hr]; rfl
    obtain ⟨e, s, r, -, g2, g3, -, g5⟩ := P1598.chunk_face G.st.real.1 hi hc hj
    obtain ⟨e', s', r', -, g2', g3', -, g5'⟩ := P1598.chunk_face Sy.real.1 hi hc hj
    obtain ⟨o1, o2⟩ := g5 ⟨a, ε, hr⟩
    obtain ⟨o1', o2'⟩ := g5' ⟨a, ε, hr⟩
    refine ⟨o1'.trans o1.symm, o2'.trans (Eq.trans ?_ o2.symm)⟩
    obtain ⟨-, -, -, h1, h2, ha⟩ := G.st.jump_data hi hj
    rw [(G.ends K hi).1] at g3'
    obtain ⟨e₁, e₂, j1, j2, -, j3, -⟩ := G.step ha (t := (pc c x P m (P1598.cI c j) (cR c j)).first) (by omega)
    cases g3.symm.trans j1
    cases g3'.symm.trans j2
    rw [g2, g2'] at j3
    obtain ⟨u, h6, h7⟩ := j3.child_face
    cases h6
    exact h7

include F in
/-- **The runs of the slices.** -/
theorem runs (j : Fin c.key.schema.chunks) : actualChunkRuns y P c.key.requests m j = part c P m x n j := by
  rw [(slice_runs Sy.real.1 j).1, (outer G K Sy j).1, (outer G K Sy j).2]
  rcases P1598.chunk_cases (c_spec j).2.1 with ⟨t, u, hr⟩ | hj
  · rw [P1598.ring_central ⟨t, u, by rw [P1598.sl_request, hr]⟩, G.runs]
    exact ((ring_ok G.st F G.st.central_tiles).2.2 j (Finset.mem_filter.2 ⟨Finset.mem_univ _, t, u, hr⟩)).1
  · have hi := (c_spec j).1
    have hmem : j ∈ ringAt c x P m (cR c j).address (sl c x P m j).first := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, rfl, rfl⟩
    obtain ⟨e, s, r, h1, h2, T⟩ := G.st.face_tiles hmem
    obtain ⟨e', s', r', -, g2', g3', g4', -⟩ := P1598.chunk_face Sy.real.1 hi (c_spec j).2.1 hj
    obtain ⟨-, -, -, h3, h4, ha⟩ := G.st.jump_data hi hj
    rw [(G.ends K hi).1] at g3'
    obtain ⟨e₁, e₂, j1, j2, j3, -⟩ := G.step ha (t := (pc c x P m (P1598.cI c j) (cR c j)).first) (by omega)
    cases h1.symm.trans j1
    cases g3'.symm.trans j2
    have hent := G.st.jump_entered ⟨_, _, hi, hj, rfl, rfl⟩
    rw [new_jump G.st hent, old_eq j1] at j3
    have j3 : e'.step = stepNew c P m x n (cR c j).address (sl c x P m j).first e.step := j3
    rw [h2, g2'] at j3
    cases j3
    rw [show ringRuns (sl c y P m j) = _ from g4']
    exact ((ring_ok G.st F T).2.2 j hmem).1

/-- The steps of the sweeps. -/
theorem item {i : Fin c.key.schema.sweeps} {t : ℕ} (h : InSweep c x P m a t i) :
    (sweepItems c y P m i)[t - (sw c x P m i).first]? = some (itemNew c P m x n a t) := by
  have hx := G.st.sweep_data i
  obtain ⟨e1, e2⟩ := G.ends K (s_spec i).1
  have e1 : (sw c y P m i).first = (sw c x P m i).first := e1
  have e2 : (sw c y P m i).last = (sw c x P m i).last := e2
  have hy : InSweep c y P m a t i := ⟨h.1, by rw [e1]; exact h.2.1, by rw [e2]; exact h.2.2⟩
  have h1 := Sy.sweep_item hy
  rw [e1] at h1
  rw [h1]
  have ha : a ∈ callers c := h.1 ▸ hx.2.2.2
  have ht : t < stopStep c x P m a := h.2.2.trans_le (h.1 ▸ hx.2.1)
  obtain ⟨-, d', -, -, -, -, h2, h3, -⟩ := G.kept (G.reader (P1920.step_reads G.whole (by omega : 0 < stopStep c x P m a)))
  have he' : (mosaicTrace y a)[t]? = some _ := List.getElem?_eq_getElem (ht.trans_le h2)
  obtain ⟨h4, h5⟩ := h3 t ht _ he'
  rw [P1598.stepAt_eq he']
  unfold P1598.codeItem
  rw [ite_eq_right (Sy.not_entered hy), h4, h5 fun h6 => G.st.not_entered h (trim_entered G.whole h6)]

theorem item_length (i : Fin c.key.schema.sweeps) : (sweepItems c y P m i).length = (sw c x P m i).last - (sw c x P m i).first := by
  obtain ⟨e1, e2⟩ := G.ends K (s_spec i).1
  rw [(Sy.sweep_data i).2.2.1]
  exact congrArg₂ _ e2 e1

/-- A retained sweep. -/
theorem kept_sweep (i : Fin c.key.schema.sweeps) (hr : c.sweepRetained i.val) : sweepItems c y P m i = sweepItems c x P m i := by
  obtain ⟨h1, h2, h3, h4⟩ := G.st.sweep_data i
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < (sw c x P m i).last - (sw c x P m i).first
  · have hs : InSweep c x P m (sR c i).address ((sw c x P m i).first + k) i := ⟨rfl, by omega, by omega⟩
    have e1 := item G K Sy hs
    have e2 := G.st.sweep_item hs
    obtain ⟨e, he⟩ := G.st.step_get h4 (t := (sw c x P m i).first + k) (by omega)
    rw [Nat.add_sub_cancel_left] at e1 e2
    rw [e1, e2, new_kept G.st hs hr, old_eq he, P1598.stepAt_eq he]
    unfold P1598.codeItem P1598.evItem
    rw [ite_eq_right (G.st.not_entered hs)]
  · rw [List.getElem?_eq_none (by rw [item_length G K Sy]; omega), List.getElem?_eq_none (by omega)]

include F in
/-- A nuisance sweep. -/
theorem free_sweep (i : Fin c.key.schema.sweeps) (hr : ¬ c.sweepRetained i.val) : sweepItems c y P m i = n.1 i ∧
    (n.1 i).map (fun z => S08.forgetStep z.1) = (sweepItems c x P m i).map fun z => S08.forgetStep z.1 := by
  obtain ⟨h1, h2, h3, h4⟩ := G.st.sweep_data i
  have hl : (n.1 i).length = (sw c x P m i).last - (sw c x P m i).first := by
    rw [(F.sweep i hr).1, P1598.actual_items, List.length_map, h3]
  have key : ∀ k < (sw c x P m i).last - (sw c x P m i).first, (sweepItems c y P m i)[k]? = (n.1 i)[k]? ∧
      ((n.1 i)[k]?).map (fun z => S08.forgetStep z.1) = ((sweepItems c x P m i)[k]?).map fun z => S08.forgetStep z.1 := by
    intro k hk
    have hs : InSweep c x P m (sR c i).address ((sw c x P m i).first + k) i := ⟨rfl, by omega, by omega⟩
    have e1 := item G K Sy hs
    have e2 := G.st.sweep_item hs
    obtain ⟨e, he⟩ := G.st.step_get h4 (t := (sw c x P m i).first + k) (by omega)
    obtain ⟨g1, g2, -⟩ := new_free G.st F hs hr he
    rw [Nat.add_sub_cancel_left] at e1 e2 g1
    rw [e1, e2, g1, P1598.stepAt_eq he]
    exact ⟨rfl, congrArg some g2⟩
  constructor <;> refine List.ext_getElem? fun k => ?_ <;> by_cases hk : k < (sw c x P m i).last - (sw c x P m i).first
  · exact (key k hk).1
  · rw [List.getElem?_eq_none (by rw [item_length G K Sy]; omega), List.getElem?_eq_none (by omega)]
  · rw [List.getElem?_map, List.getElem?_map]; exact (key k hk).2
  · rw [List.getElem?_eq_none (by rw [List.length_map]; omega), List.getElem?_eq_none (by rw [List.length_map]; omega)]

theorem stop_eq (ha : a ∈ callers c) : stopStep c y P m a = stopStep c x P m a := by
  obtain ⟨j, t, hj⟩ := G.st.term ha
  rw [Sy.stop_terminal hj, G.st.stop_terminal hj, (G.ends K hj).1]

/-- **The last disk of each caller.** -/
theorem rest (ha : a ∈ callers c) : restOf c y P m a = restNew c P m x n a := by
  have hstop := stop_eq G K Sy ha
  by_cases hk : a ∈ callers (trim c x)
  · obtain ⟨-, d', -, hd', -, -, h1, -, h2, h3⟩ := G.kept hk
    unfold restOf
    rw [hd', Option.map_some, Option.getD_some, P1598.code_rest hd', hstop, min_eq_left h1]
    split_ifs with h0
    · exact h3 h0
    · have he' : (mosaicTrace y a)[stopStep c x P m a - 1]? = some _ := List.getElem?_eq_getElem (by omega)
      obtain ⟨_, _, _, _, _, h4⟩ := step_data hd' he'
      rw [Nat.sub_add_cancel (by omega)] at h4
      rw [h4, Option.map_some, Option.getD_some]
      exact h2 (by omega) _ he'
  · have hk : Kept c x a := by
      by_contra h'; exact hk ((trim_callers G.whole).2 ⟨ha, h'⟩)
    obtain ⟨l, d, e, q1, q2, q3, q4, q5, q6⟩ := kid_at G.whole ha hk.1 hk.2.1
    obtain ⟨-, d', -, hd', -, -, h1, h2, -⟩ := G.kept (G.reader (P1920.child_reads G.whole ha hk.1 hk.2.1))
    obtain ⟨e', he'⟩ : ∃ e', (mosaicTrace y a.dropLast)[l]? = some e' := ⟨_, List.getElem?_eq_getElem (q2.trans_le h1)⟩
    have hy : mosaicCaller y a = some (detachedCaller y.2.1 d' e') := by
      obtain ⟨s, hs⟩ := P1596.child_of hk.1 hk.2.1
      have hl := (G.born ha hk.1 hk.2.1).trans q1
      rw [hs] at hl ⊢
      exact caller_next hd' hl he'
    have h3 := (h2 l q2 _ he').2 fun h => by
      obtain ⟨b, hb, ⟨b1, b2, b3⟩, b4⟩ := P1596.mem_entered.1 h
      obtain ⟨hb, hb'⟩ := (trim_callers G.whole).1 hb
      exact hb' ((whole_half G.whole).inj _ hb _ ha b1 b2 hk.1 hk.2.1 b3 (b4.trans q1.symm) ▸ hk)
    have hex : ∃ b ∈ callers c, Kept c x b ∧ b.dropLast = a.dropLast ∧ childStep x b = some l := ⟨a, ha, hk, rfl, q1⟩
    rw [new_jump G.st q3] at h3
    dsimp only at h3
    rw [dite_eq_left hex, choose_child G.whole ha hk q1 hex] at h3
    unfold restOf
    rw [hy, Option.map_some, Option.getD_some, P1598.code_rest hy, hstop, kept_stop G.whole hk, Nat.zero_min, ite_eq_left rfl, detached_disk]
    exact h3

theorem disk {q : ℕ} {t} (hq : (rq c)[q]? = some (.terminal a t)) : termDisk c y P m q = diskNew c P m x n q := by
  obtain ⟨ha, h1, -⟩ := Sy.rest_terminal hq
  rw [← h1, rest G K Sy ha, rest_new G.st hq]

include F

theorem same : Same c P m x y where
  moves := fun i => by
    by_cases h : i < c.key.schema.sweeps
    · rw [P1598.actual_items, P1598.actual_items, List.map_map, List.map_map]
      by_cases hr : c.sweepRetained i
      · rw [kept_sweep G K Sy ⟨i, h⟩ hr]
      · obtain ⟨h1, h2⟩ := free_sweep G K Sy F ⟨i, h⟩ hr
        rw [h1]; exact h2
    · rw [P1921.no_sweep x h, P1921.no_sweep y h]
  sweep := fun i hr => by
    by_cases h : i < c.key.schema.sweeps
    · rw [P1598.actual_items, P1598.actual_items, kept_sweep G K Sy ⟨i, h⟩ hr]
    · rw [P1921.no_sweep x h, P1921.no_sweep y h]
  count := fun j => by rw [runs G K Sy F]; exact (part_ok G.st F j).1
  sum := fun j => by rw [runs G K Sy F]; exact (part_ok G.st F j).2
  runs := fun j hj => by rw [runs G K Sy F]; exact ite_eq_left hj
  disk := fun b q hq => by
    have hk : P1598.termKept c q := ⟨b, hq⟩
    obtain ⟨a, t, h⟩ := P1598.kept_terminal G.st.real hk
    rw [disk G K Sy h]
    exact dite_eq_right fun h' => h'.1.2 hk
  mark := G.mark

/-- **The nuisance data of y are n.** -/
theorem nuisance : npart c P m y = n := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun i => ?_))
  · change (if c.sweepRetained i.val then [] else _) = _
    split_ifs with h
    · exact (F.sweep0 i h).symm
    · rw [P1598.actual_items, List.map_map, ← (free_sweep G K Sy F i h).1]
      exact List.map_id _
  · change (if c.chunkRetained j then [] else _) = _
    split_ifs with h
    · exact (F.chunk0 j h).symm
    · rw [runs G K Sy F]; exact ite_eq_right h
  · change (if FreeTerminal c i.val then _ else _) = _
    split_ifs with h
    · obtain ⟨a, t, hq⟩ : ∃ a t, (rq c)[i.val]? = some (.terminal a t) := by
        have h1 := h.1
        unfold retainedTerminal at h1
        split at h1
        · rename_i a t h2; exact ⟨a, t, h2⟩
        · cases h1
      obtain ⟨D, -, h1, -⟩ := F.term i h
      rw [(Sy.rest_terminal hq).2.2, disk G K Sy hq, h1]
      unfold diskNew
      rw [dite_eq_left ⟨h, i.isLt⟩, h1]; rfl
    · exact (F.term0 i h).symm

end Shown
end CriticalFK.P1984
