import CriticalFK.P2154Items

/-! P2154. The place of a nuisance entry of a realized chart is a rest or a step which is not entered, and the entry has the perimeter which is
needed there. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen Site)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

open P2119 (site header)

/-- A step of a sweep is not entered and is seen. -/
theorem sweep_seen (W : Good c P m x) {j a t u k} (hj : (rq c)[j]? = some (MosaicRequest.sweep a t u)) {e}
    (he : (pc c x P m j (.sweep a t u)).events[k]? = some e) : a ∈ callers c ∧ (pc c x P m j (.sweep a t u)).first + k < stopStep c x P m a ∧
      (pc c x P m j (.sweep a t u)).first + k ∉ entered c x a ∧ (mosaicTrace x a)[(pc c x P m j (.sweep a t u)).first + k]? = some e := by
  have hmem := pc_mem (x := x) (P := P) (m := m) hj
  have ha : a ∈ callers c := by have := address_caller hmem; rwa [pc_request] at this
  have h1 := P1118.sweep_event (P := P) (m := m) rfl he
  have h2 := last_le_stop (c := c) hmem
  rw [pc_request] at h2
  have h3 : (pc c x P m j (.sweep a t u)).events = ((mosaicTrace x a).drop (pc c x P m j (.sweep a t u)).first).take
    ((pc c x P m j (.sweep a t u)).last - (pc c x P m j (.sweep a t u)).first) := rfl
  have h4 : k < (pc c x P m j (.sweep a t u)).last - (pc c x P m j (.sweep a t u)).first := by
    have := (List.getElem?_eq_some_iff.1 he).1
    rw [h3, List.length_take] at this
    omega
  refine ⟨ha, lt_of_lt_of_le (by omega) h2, fun h => ?_, h1⟩
  have := sweep_free W h hj (Nat.le_add_right _ _)
  omega

theorem fit_of (W : Good c P m x) {i : ℕ} {s : Site} {G : Filling} (hs : site c P m x i = some s) (hG : (header c P m x).2 i = some G.1) :
    Fit c P m x s G := by
  have hG : (nuisanceEntry c x P m i).map (·.disk.filling.1) = some G.1 := hG
  unfold P2119.site at hs
  unfold nuisanceEntry at hG
  dsimp only at hG
  by_cases hg : ∃ g ∈ c.groups, i.unpair.1 ∈ g
  · rw [ite_eq_left hg] at hs; cases hs
  rw [ite_eq_right hg] at hs hG
  obtain ⟨p, hp, hs⟩ := Option.bind_eq_some_iff.1 hs
  rw [show (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]? = some p from hp] at hG
  simp only [bind, Option.bind_some] at hG
  obtain ⟨r, hr, rfl⟩ : ∃ r, (rq c)[i.unpair.1]? = some r ∧ p = pc c x P m i.unpair.1 r := by
    cases hr : (rq c)[i.unpair.1]? with
    | none => rw [P865.pieces_get, P865.pieceAt, hr] at hp; cases hp
    | some r => rw [pc_get hr] at hp; exact ⟨r, rfl, (Option.some.inj hp).symm⟩
  rw [pc_request] at hs hG
  cases r with
  | terminal a t =>
    dsimp only at hs hG
    by_cases h0 : i.unpair.2 = 0
    swap
    · rw [ite_eq_right h0] at hs; cases hs
    rw [ite_eq_left h0] at hs hG
    cases hs
    obtain ⟨ha, h1, -⟩ := rest_terminal W hr
    refine ⟨ha, fun _ => ?_, fun t h => by cases h⟩
    rw [h1]
    unfold P1598.termDisk
    rw [pc_get hr, Option.bind_some]
    unfold terminalEntry at hG
    unfold MosaicPiece.terminalDisk
    simp only [pc_request, bind] at hG
    obtain ⟨d, hd⟩ := caller W ha
    rw [show mosaicCaller x (MosaicRequest.terminal a t).address = some d from hd, Option.bind_some] at hG
    cases hD : (pc c x P m i.unpair.1 (.terminal a t)).terminalCell with
    | none => rw [hD] at hG; cases hG
    | some D =>
      rw [hD, Option.bind_some] at hG
      simp only [Option.map_some, Option.getD_some]
      split_ifs at hG with h2
      · have h3 : D.filling.1 = d.disk.filling.1 := by
          obtain ⟨h2, h4⟩ := h2
          have h5 : mosaicState x a (pc c x P m i.unpair.1 (.terminal a t)).last = (pc c x P m i.unpair.1 (.terminal a t)).after := rfl
          rw [h2] at h5
          unfold MosaicPiece.terminalCell at hD
          rw [← h5, P874.requestState_zero hd] at hD
          simp only [Option.map_some, pc_request, MosaicRequest.address, h2, hd, Option.getD_some, h4, and_self, ite_true, Option.some.injEq] at hD
          rw [← hD]; rfl
        rw [h3]; exact (Option.some.inj hG).symm
      · exact (Option.some.inj hG).symm
  | sweep a t u =>
    dsimp only at hs hG
    set p := pc c x P m i.unpair.1 (.sweep a t u) with hpdef
    obtain ⟨k, hk, hs⟩ := Option.map_eq_some_iff.1 hs
    have hkl : k < p.events.length := by
      have := List.mem_of_getElem? hk
      rw [List.mem_mergeSort] at this
      exact List.mem_range.1 this
    obtain ⟨e, he⟩ : ∃ e, p.events[k]? = some e := ⟨_, List.getElem?_eq_getElem hkl⟩
    obtain ⟨ha, h1, h2, h3⟩ := sweep_seen W hr he
    obtain ⟨d, hd⟩ := caller W ha
    let f : ℕ → FanCaller (ST1.representative x.2.1.1.1) := fun s => (sweepEntry x p s).getD d
    have hentry : ∀ s < p.events.length, ∃ e, p.events[s]? = some e ∧ sweepEntry x p s = some (detachedCaller x.2.1 d e) := by
      intro s hs
      refine ⟨_, List.getElem?_eq_getElem hs, ?_⟩
      unfold sweepEntry
      rw [show mosaicCaller x p.request.address = some d by rw [hpdef, pc_request]; exact hd, List.getElem?_eq_getElem hs]; rfl
    have hf : ∀ s < p.events.length, (f s).disk.filling.1 = ((p.events[s]?).map (·.child.filling.1)).getD 0 := by
      intro s hs
      obtain ⟨e, h1, h2⟩ := hentry s hs
      simp only [f, h1, h2, Option.getD_some, Option.map_some, P1984.detached_disk]
    have hl : (List.range p.events.length).filterMap (sweepEntry x p) = (List.range p.events.length).map f := by
      rw [← List.filterMap_eq_map]
      refine List.filterMap_congr fun s hs => ?_
      obtain ⟨e, -, h2⟩ := hentry s (List.mem_range.1 hs)
      simp only [f, h2, Option.getD_some, Function.comp_apply]
    rw [hl, ← List.map_mergeSort (r := fun s t => decide (((p.events[s]?).map (·.child.filling.1)).getD 0 ≥ ((p.events[t]?).map (·.child.filling.1)).getD 0)),
      List.getElem?_map, hk, Option.map_some, Option.map_some, hf k hkl, he] at hG
    · subst hs
      refine ⟨ha, (by intro h; cases h), fun t' ht' => ?_⟩
      cases ht'
      refine ⟨h1, h2, fun e' he' => ?_⟩
      rw [h3] at he'
      cases he'
      rw [(good_at h3).1]
      exact (Option.some.inj hG).symm
    · intro s hs t ht
      rw [hf s (List.mem_range.1 hs), hf t (List.mem_range.1 ht)]
  | _ => cases hs

end CriticalFK.P2154
