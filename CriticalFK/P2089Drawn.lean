import CriticalFK.P2089Legal
import CriticalFK.P2089Ring
import CriticalFK.P1988Chart

/-! P2089. **A chart is drawn with its own key** (`own_drawn`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2089
open I01 P1893 P1987
open P1302 (callers childStep readsTarget stopStep entered)
open P1751 (requests)
open P1752 (pieceOf durOf outerOf)
open P1598 (rq pc sw sR sI s_spec sw_get sw_request pc_request sweepItems stepAt codeItem restOf termDisk)
open P1921 (St ent)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address}

/-- The own place of a cut is the cut. -/
theorem place_first (D : Draft c P m x) (hx : codeAt c P m x = c) {j r} (hj : (requests c)[j]? = some r) (hr : r.isSweep = true ∨ r.isJump = true) :
    placeOf c P m x (keyOf c P m x) r.address (pieceOf c x P m j r).first = (pieceOf c x P m j r).first := by
  have G := P1921.st_of (D.whole hx)
  have ha : r.address ∈ callers c := by
    have := P1302.address_caller (P1598.pc_mem (x := x) (P := P) (m := m) hj)
    rwa [pc_request] at this
  obtain ⟨L, hL⟩ := row_of D hx ha
  have key : ∀ i s, i ∈ L → (requests c)[i]? = some s → s.address = r.address →
      placeOf c P m x (keyOf c P m x) r.address (pieceOf c x P m i s).first = (pieceOf c x P m i s).first := by
    intro i s hi hs _
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hi
    obtain ⟨h1, h2⟩ := hL.first q i s hq hs
    rw [h2, ← h1]
  rcases hr with hr | hr
  · exact key j r (hL.sweep j r hj hr rfl (sweep_piece G hj hr).2.1) hj rfl
  · have h1 := P1921.piece_desig G hj hr
    obtain ⟨e, -, -, h2, h3, -⟩ := G.jump_data hj hr
    obtain ⟨i, hi, s, h4, h5, h6⟩ := hL.jump j _ h1 (by omega)
    obtain ⟨s', -, -, h7, -, h8, h9, -⟩ := P1921.desig_piece G h6
    cases h4.symm.trans h7
    have := key i s hi h4 h8
    change placeOf c P m x (keyOf c P m x) r.address (pc c x P m i s).first = (pc c x P m i s).first at this
    rwa [h9] at this

theorem place_stop (D : Draft c P m x) (hx : codeAt c P m x = c) (ha : a ∈ callers c) :
    placeOf c P m x (keyOf c P m x) a (stopStep c x P m a) = stopStep c x P m a := by
  obtain ⟨L, hL⟩ := row_of D hx ha
  obtain ⟨h1, h2⟩ := hL.stop
  rw [h2, ← h1]

theorem place_jump_at (D : Draft c P m x) (hx : codeAt c P m x = c) {j l} (h : designatedStep x P (requests c) m a j = some l) :
    placeOf c P m x (keyOf c P m x) a l = l := by
  obtain ⟨r, -, -, h1, h2, rfl, h4, -⟩ := P1921.desig_piece (P1921.st_of (D.whole hx)) h
  rw [← h4]; exact place_first D hx h1 (.inr h2)

theorem piece_sweep {j r} (hj : (requests c)[j]? = some r) (hr : r.isSweep = true) : ∃ i : Fin c.key.schema.sweeps, i.val = sweepRank (requests c) j ∧
    sw c x P m i = pc c x P m j r ∧ sR c i = r := by
  have hlt : sweepRank (requests c) j < c.key.schema.sweeps :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ hj hr)).1
  have h1 : sw c x P m ⟨_, hlt⟩ = pc c x P m j r := Option.some.inj ((sw_get ⟨_, hlt⟩).symm.trans (P865.sweep_value hj hr))
  refine ⟨⟨_, hlt⟩, rfl, h1, ?_⟩
  have h2 := congrArg (·.request) h1
  rwa [sw_request, pc_request] at h2

/-- The items of a sweep are a piece of the steps of the caller. -/
theorem sweep_take (G : St c P m x) {j a t u} (hj : (requests c)[j]? = some (.sweep a t u)) :
    (((own c P m x).sheet a).steps.drop (stp c P m x a t)).take (durOf c (keyOf c P m x) j) = sweepItems c x P m (sweepRank (requests c) j) := by
  obtain ⟨i, h1, h2, h3⟩ := piece_sweep (x := x) (P := P) (m := m) hj rfl
  obtain ⟨g1, g2, g3, g4⟩ := G.sweep_data i
  have h4 : durOf c (keyOf c P m x) j = (pieceOf c x P m j (.sweep a t u)).last - (pieceOf c x P m j (.sweep a t u)).first := (P1752.durOf_eq G.real hj rfl).2
  have h5 : stp c P m x a t = (sw c x P m i).first := by rw [h2]; rfl
  have h6 : durOf c (keyOf c P m x) j = (sw c x P m i).last - (sw c x P m i).first := by rw [h4, h2]
  rw [← h1, h5, h6]
  rw [h3] at g2
  change _ ≤ stopStep c x P m a at g2
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_take]
  split_ifs with hn
  · have hI : P1598.InSweep c x P m a ((sw c x P m i).first + n) i := ⟨by rw [h3]; rfl, by omega, by omega⟩
    have h7 := G.sweep_item hI
    rw [Nat.add_sub_cancel_left] at h7
    rw [h7, List.getElem?_drop]
    exact own_get (by omega)
  · exact (List.getElem?_eq_none (by omega)).symm

theorem val_first {q : S12.CoordinateKey} (hq : q ∈ c.key.schema.first) (hn : ∀ a j, q ≠ .freshMark a j) :
    val c (keyOf c P m x) q = mosaicFirstValue x P c.key.requests m q := P1117.first_value q hq hn

theorem val_mark {b : BirthMark} (hb : b ∈ c.key.marks) : val c (keyOf c P m x) (.freshMark (Encodable.encode b.1) b.2) = birthMarkValue x b := by
  have hK : S12.CoordinateKey.freshMark (Encodable.encode b.1) b.2 ∈ c.key.schema.first := List.mem_append_right _ (List.mem_map.2 ⟨b, hb, rfl⟩)
  obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem hK
  have h : ∃ i : Fin c.firsts, c.key.schema.first[i] = S12.CoordinateKey.freshMark (Encodable.encode b.1) b.2 := ⟨⟨k, hk⟩, hkq⟩
  change firstValue c (chartCoordinates c.key x P m).Y _ = _
  unfold firstValue
  rw [dite_eq_left h]
  unfold chartCoordinates
  dsimp only
  rw [h.choose_spec]
  dsimp only
  rw [Encodable.encodek]; rfl

/-- **The chart is drawn with its own key.** -/
theorem own_drawn (hs : c.Separable) (D : Draft c P m x) (hx : codeAt c P m x = c) :
    Drawn c P m x P (keyOf c P m x) (own c P m x) := by
  have W := D.whole hx
  have G := P1921.st_of W
  refine ⟨fun b hb h1 h2 => ?_, fun a ha => ?_, fun j a t u hj => ?_, fun j a t u hj b i hi => ?_, fun j a ε hj => ?_, fun j r hj hr => ?_,
    mid_drawn hs G, fun a ha => ?_, fun a i ha => ?_, fun j a t hj b i hi => ?_, fun a ha e he s runs hr => ?_⟩
  · obtain ⟨i, r, h3, h4, h5, l, h6, h7⟩ := P1988.designated D hb h1 h2
    exact ⟨l, h6, by rw [own_born h6, place_jump_at D hx h7]⟩
  · rw [own_length, place_stop D hx ha]
  · have h1 : placeOf c P m x (keyOf c P m x) a (stp c P m x a t) = stp c P m x a t := place_first D hx hj (.inl rfl)
    rw [h1, sweep_take G hj]
    have h2 : keyWord c (keyOf c P m x) (sweepRank (requests c) j) = _ := P562.raw_key_word ..
    rw [h2, P1598.actual_items, List.map_map]; rfl
  · have h1 : placeOf c P m x (keyOf c P m x) a (stp c P m x a t) = stp c P m x a t := place_first D hx hj (.inl rfl)
    rw [h1, sweep_take G hj, ← hi]
    have h2 := P1598.actual_items (c := c) (x := x) (P := P) (m := m) (compiledLayout c b).sweeps[i]
    have h3 := congrArg (List.map Prod.snd) h2
    rw [List.map_map] at h3
    have h4 : (sweepItems c x P m (compiledLayout c b).sweeps[i]).map (Prod.snd ∘ fun z => (S08.forgetStep z.1, z)) = sweepItems c x P m (compiledLayout c b).sweeps[i] :=
      List.map_id _
    rw [h4] at h3
    rw [← h3]
    exact (List.ofFn_getElem_eq_map (actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i]) Prod.snd).symm
  · obtain ⟨e, h1, h2, h3, h4⟩ := P1960.jump_get G.real hj rfl
    simp only [P1923.isUp, Bool.false_eq_true, ite_false] at h4
    obtain ⟨s, k, h4⟩ := h4
    obtain ⟨e', -, h5, h6, h7, -⟩ := G.jump_data hj rfl
    cases h3.symm.trans h5
    have h8 : designatedStep x P (requests c) m a j = some (pc c x P m j (.bridge a ε)).first := P1921.piece_desig G hj rfl
    refine ⟨_, e, s, k, k, (stepAt c x a (pc c x P m j (.bridge a ε)).first).2, h8, h3, h4, ?_, ?_⟩
    · rw [place_jump_at D hx h8, own_get (by change _ ≤ stopStep c x P m a at h7; omega)]
      exact congrArg some (Prod.ext ((congrArg Prod.fst (P1598.stepAt_eq h3)).trans h4) rfl)
    · rw [val_first (P1960.bridge_mem hj) (by simp)]
      exact (P865.cutAt_eq hj h1 h4).symm
  · obtain ⟨l, e, s, runs, h1, h2, h3, h4, h5⟩ := face_drawn hs G hj hr
    obtain ⟨e', -, -, h6, h7, -⟩ := G.jump_data hj (P865.ring_jump hr).1
    refine ⟨l, e, s, runs, runs, (stepAt c x r.address l).2, h1, h2, h3, ?_, h5⟩
    have h8 : l < stopStep c x P m r.address := by rw [h4]; change (pc c x P m j r).first < _; omega
    rw [place_jump_at D hx h1, own_get h8]
    exact congrArg some (Prod.ext ((congrArg Prod.fst (P1598.stepAt_eq h2)).trans h3) rfl)
  · rw [val_mark ha]
    rw [show ((own c P m x).sheet a).source = ((mosaicCaller x a).map (·.sourceIndex)).getD 0 from rfl]
    simp only [birthMarkValue]
    cases mosaicCaller x a <;> rfl
  · obtain ⟨a', h1, h2, h3, h4⟩ := P1598.mark_source G.real ha
    obtain ⟨d, hd⟩ := G.caller h1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_right_cancel_iff] at h3 h4
    obtain ⟨j, h4, rfl⟩ := h4
    have h5 : poolBirth x a = a := by rw [h3]; exact P1984.birth_birth G h1 hd
    refine ⟨ent x a i, ?_, ?_⟩
    · rw [own_list h5, List.getElem?_map, List.getElem?_range (h3 ▸ P1920.index_lt h2 h4)]; rfl
    · rw [val_mark ha]
      unfold ent
      simp only [birthMarkValue]
      cases mosaicCaller x a <;> rfl
  · obtain ⟨-, h1, -⟩ := G.rest_terminal hj
    change restOf c x P m a = _
    rw [h1, ← hi]; rfl
  · obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨h1, rfl⟩ := own_step ht
    obtain ⟨e, h2⟩ := G.step_get ha h1
    rw [P1598.stepAt_eq h2] at hr
    simp only [codeItem] at hr
    have key : ∃ p ∈ finiteMosaicPieces x P c.key.requests m, e ∈ p.events := by
      rcases (G.covered ha h1).imp_right (G.entered_iff ha).1 with ⟨i, hi⟩ | ⟨i, r, h3, h4, rfl, h6⟩
      · obtain ⟨k1, k2, k3⟩ := hi
        obtain ⟨-, j, b, u, v, k4, k5⟩ := P1118.sweep_piece (sw_get (x := x) (P := P) (m := m) i)
        have hb : b = a := by rw [sw_request] at k4; rw [← k1, k4]; rfl
        subst hb
        refine ⟨_, P1598.sw_mem i, ?_⟩
        have k6 : (sw c x P m i).events = ((mosaicTrace x b).drop (sw c x P m i).first).take ((sw c x P m i).last - (sw c x P m i).first) := by
          rw [k5]; rfl
        rw [k6]
        refine List.mem_of_getElem? (i := t - (sw c x P m i).first) ?_
        rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' k2, h2]
      · obtain ⟨e', k1, k2, -⟩ := G.jump_data h3 h4
        rw [h6] at k2
        cases h2.symm.trans k2
        exact ⟨_, P1598.pc_mem h3, by rw [k1]; exact List.mem_singleton_self _⟩
    obtain ⟨p, h3, h4⟩ := key
    exact D.2.2.1.1.1 p h3 e h4 s runs hr

end CriticalFK.P2089
