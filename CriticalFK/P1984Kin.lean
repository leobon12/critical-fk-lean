import CriticalFK.P1984Birth
import CriticalFK.P1615Step

/-! P1984: two maps whose charts have the same moves, births, sources and list entries (`Kin`). One permutation of the labels carries all
frames of the callers (`Kin.caller_rel`, `Kin.frames`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865
open P1302 (callers childStep readsTarget entered)
open P1980 (mapF)

variable {c : FiniteChartCode} {x y : PalmSample} {a a' b : S12.Address}

/-- The same step, but for the runs of a ring with the same number of outer edges. -/
def Alike (s s' : F14.Step) : Prop := (∃ σ j, s = .bridge σ j ∧ s' = .bridge σ j) ∨ ∃ σ r r', s = .face σ r ∧ s' = .face σ r' ∧ r'.length = r.length

/-- Place on the rim of the birth of the entry j of the list. -/
def slotNo (x : PalmSample) (d : FanCaller (ST1.representative x.2.1.1.1)) (j : ℕ) : Option ℕ :=
  (cyclicSlot d.originalRim.length (targetSeed x.2.1.2 d.poolKey j)).map Fin.val

/-- Same moves, births, sources and entries. N: number of steps which are compared; L: number of entries. -/
structure Kin (c : FiniteChartCode) (x y : PalmSample) (N L : S12.Address → ℕ) : Prop where
  left : Half c x
  right : Half c y
  bx : 0 < palmBlue x
  blue : palmBlue y = palmBlue x
  red : palmRed y = palmRed x
  par : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → readsTarget c b.dropLast
  born : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → childStep y b = childStep x b
  low : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∀ l, childStep x b = some l → l < N b.dropLast
  step : ∀ a ∈ callers c, ∀ t < N a, ∃ e e', (mosaicTrace x a)[t]? = some e ∧ (mosaicTrace y a)[t]? = some e' ∧ Alike e.step e'.step ∧
    (t ∈ entered c x a → e'.step.child = e.step.child)
  full : ∀ a ∈ callers c, ∀ d, mosaicCaller x a = some d → 0 < d.disk.boundary.length
  src : ∀ a, readsTarget c a → ∀ d d', mosaicCaller x a = some d → mosaicCaller y a = some d' → d.fresh = true → d'.fresh = true →
    d'.sourceIndex = d.sourceIndex
  idx : ∀ a, readsTarget c a → ∀ d d', mosaicCaller x a = some d → mosaicCaller y a = some d' → d.fresh = true → d'.fresh = true →
    d'.originalRim.length = d.originalRim.length → ∀ j < L a, slotNo y d' j = slotNo x d j
  few : ∀ a ∈ callers c, readsTarget c a ∨ poolBirth x a ≠ a → ∀ j, targetPoolIndex x a = some j → j < L (poolBirth x a)
  aim : P1920.Aimed c x

theorem frame_event {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    (hv : IsPeelEvent x.2.1 z e) {s j} (hs : e.step = .bridge s j) (φ : ℕ → ℕ) :
    mapF φ e.after.frame = P1893.survivor (mapF φ z.frame) (.bridge s j) := by
  obtain ⟨-, -, h1, -, h2⟩ := hv
  rcases e with ⟨step, inst, C, Z⟩
  dsimp only at hs h1 h2 ⊢
  subst hs
  cases inst with
  | face => cases h2
  | bridge s' j' q =>
    obtain ⟨rfl, rfl, -⟩ := h2
    exact P1980.bridge_map φ h1

theorem map_id_frame (w : SlotFrame) : mapF id w = w := by cases w; simp [mapF]

theorem Alike.child_bridge {s j} {t : F14.Step} (h : Alike (.bridge s j) t) : t = .bridge s j := by
  rcases h with ⟨σ, i, h1, h2⟩ | ⟨σ, r, r', h1, -⟩
  · cases h1; exact h2
  · cases h1

theorem Alike.child_face {s r} {t : F14.Step} (h : Alike (.face s r) t) : ∃ r', t = .face s r' ∧ r'.length = r.length := by
  rcases h with ⟨σ, i, h1, -⟩ | ⟨σ, r, r', h1, h2, h3⟩
  · cases h1
  · cases h1; exact ⟨r', h2, h3⟩

/-- Place on the boundary after a ring step of the j-th new slot of the side. -/
def newAt (s : F14.Side) (N j : ℕ) : ℕ := if s = .left then N - 2 - j else j

/-- The new slots of a ring step, read on the boundary. -/
theorem face_new {k} (hk : mosaicCaller x a = some k) {t : ℕ} {z e s runs} (hz : mosaicState x a t = some z) (he : (mosaicTrace x a)[t]? = some e)
    (hs : e.step = .face s runs) (h2 : 2 ≤ runs.length) : ∃ xs : List ℕ, xs.length = runs.length - 2 ∧
      e.after.frame = z.frame.replace s (z.frame.sideList s ++ xs) e.after.frame.active ∧
      e.after.disk.boundary[newAt s runs.length (runs.length - 2)]? = some e.after.frame.active ∧
      ∀ j < runs.length - 2, xs[j]? = e.after.disk.boundary[newAt s runs.length j]? := by
  obtain ⟨z', hz', hv, hx, hsp, hn⟩ := step_data hk he
  cases hz.symm.trans hz'
  have h0 : 0 < (mosaicTrace x a).length := (Nat.zero_le t).trans_lt (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨xs, hlen, hfr⟩ : ∃ xs : List ℕ, xs.length = runs.length - 2 ∧ e.after.frame = z.frame.replace s (z.frame.sideList s ++ xs) e.after.frame.active := by
    obtain ⟨-, -, h1, -, h3⟩ := hv
    rcases e with ⟨step, inst, C, Z⟩
    dsimp only at hs h1 h3 ⊢
    subst hs
    cases inst with
    | bridge => cases h3
    | face s' m xs co =>
      obtain ⟨rfl, rfl, -⟩ := h3
      change faceSlots _ _ _ _ _ = _ at h1
      rw [P160.face_eq] at h1
      split_ifs at h1 with q1 q2 q3 q4
      · omega
      · obtain ⟨u, hu, h1⟩ := Option.bind_eq_some_iff.1 h1
        have h1 := Option.some.inj h1
        refine ⟨xs.dropLast, by rw [List.length_dropLast]; omega, ?_⟩
        rw [← h1]; cases s <;> rfl
  have ha : e.after.disk.boundary[P1648.act0 s runs.length]?.getD 0 = e.after.frame.active :=
    ((P1646.Gap5_of.2 _ _ _ z e s runs hz he hs).2.2 h2).symm
  have hside : e.after.frame.sideList s = z.frame.sideList s ++ xs := by
    rw [hfr]; cases s <;> rfl
  have hB : e.after.disk.boundary.length = e.after.frame.left.length + e.after.frame.right.length + 2 := by
    obtain ⟨-, -, i, hr⟩ := hv.2.1
    have := congrArg List.length hr
    simp only [SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this
    omega
  have hge : runs.length ≤ e.after.disk.boundary.length := by
    have := congrArg List.length hside
    rw [List.length_append, hlen] at this
    cases s <;> simp only [SlotFrame.sideList] at this <;> omega
  have hact : e.after.disk.boundary[P1648.act0 s runs.length]? = some e.after.frame.active := by
    have hlt : P1648.act0 s runs.length < e.after.disk.boundary.length := by unfold P1648.act0; split_ifs <;> omega
    rw [List.getElem?_eq_getElem hlt] at ha ⊢
    simpa using ha
  refine ⟨xs, hlen, hfr, ?_, fun j hj => ?_⟩
  · rw [← hact]; congr 1; unfold newAt P1648.act0; split_ifs <;> omega
  · obtain ⟨-, h3, -⟩ := P1648.slot_place hv.2.1 hact
    have h4 : xs[j]? = some xs[j] := List.getElem?_eq_getElem (by omega)
    have h5 : (e.after.frame.sideList s)[(z.frame.sideList s).length + j]? = some xs[j] := by
      rw [hside, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, h4]
    obtain ⟨p, hp, h6⟩ := h3 s _ _ h5
    have hpl := (List.getElem?_eq_some_iff.1 hp).1
    rw [h4, ← hp]
    congr 1
    rw [hside, List.length_append, hlen] at h6
    unfold newAt
    unfold P1648.act0 at h6
    cases s <;> simp only [P1648.sg, reduceCtorEq, ite_true, ite_false] at h6 ⊢ <;> push_cast at h6 <;> omega

theorem map_eq {φ : ℕ → ℕ} {l l' : List ℕ} (hl : l'.length = l.length) (h : ∀ i < l.length, ∀ v v', l[i]? = some v → l'[i]? = some v' → v' = φ v) :
    l' = l.map φ := by
  refine List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_
  rw [List.getElem_map]
  exact h i (by simpa using h2) _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)

/-- The permutation carries the names in use. -/
def Carries (c : FiniteChartCode) (x y : PalmSample) (φ : ℕ → ℕ) : Prop := ∀ q, Ok c q → ∀ v v', nm x q v → nm y q v' → v' = φ v

/-- **One step**: the frames after alike steps correspond, and the disks cut off. -/
theorem step_rel {φ : ℕ → ℕ} (hφ : Carries c x y φ) (ha : a ∈ callers c) {k k'} (hk : mosaicCaller x a = some k) (hk' : mosaicCaller y a = some k')
    {t : ℕ} {z z' e e'} (hz : mosaicState x a t = some z) (hz' : mosaicState y a t = some z') (he : (mosaicTrace x a)[t]? = some e)
    (he' : (mosaicTrace y a)[t]? = some e') (hs : Alike e.step e'.step) (hf : z'.frame = mapF φ z.frame) :
    e'.after.frame = mapF φ e.after.frame ∧ (e'.step.child = e.step.child → e'.child.boundary = e.child.boundary.map φ) ∧
      ∀ s runs, e.step = .face s runs → ∀ i, i + 1 < runs.length → e'.after.disk.boundary[i]? = (e.after.disk.boundary[i]?).map φ := by
  obtain ⟨z1, hz1, hv, -, -, -⟩ := step_data hk he
  obtain ⟨z1', hz1', hv', -, -, -⟩ := step_data hk' he'
  cases hz.symm.trans hz1
  cases hz'.symm.trans hz1'
  have cl : ∀ {x : PalmSample} {z e}, IsPeelEvent x.2.1 z e → e.child.boundary.length = e.step.child := fun h => by
    rw [P656.boundary_length]; exact P1615.event_child_per h
  cases h1 : e.step with
  | bridge s j =>
    rw [h1] at hs
    have h2 := hs.child_bridge
    refine ⟨?_, fun _ => ?_, fun _ _ h => by cases h⟩
    · have h3 := frame_event hv' h2 id
      rw [map_id_frame, map_id_frame, hf] at h3
      rw [h3, frame_event hv h1]
    · rw [P799.bridgeBoundaries_of _ _ _ _ hv' s j h2, P799.bridgeBoundaries_of _ _ _ _ hv s j h1, hf]
      cases s <;> simp [P799.bridgeList, SlotFrame.sideList, mapF, List.map_drop, List.map_reverse]
  | face s runs =>
    rw [h1] at hs
    obtain ⟨runs', h2, hr⟩ := hs.child_face
    have hnew : ∀ i, i + 1 < runs.length → ∀ v v', e.after.disk.boundary[i]? = some v → e'.after.disk.boundary[i]? = some v' → v' = φ v := by
      intro i hi v v' hv1 hv2
      exact hφ (a, some t, false, i) ⟨ha, by simp⟩ v v' ⟨z, e, s, runs, hz, he, h1, by simpa using ⟨hi, hv1⟩⟩
        ⟨z', e', s, runs', hz', he', h2, by simpa using ⟨hr ▸ hi, hv2⟩⟩
    have hlenB : ∀ {x : PalmSample} {a : S12.Address} {k t z e s runs}, mosaicCaller x a = some k → mosaicState x a t = some z → (mosaicTrace x a)[t]? = some e →
        e.step = .face s runs → ∀ i, i + 1 < runs.length → i < e.after.disk.boundary.length := by
      intro x a k t z e s runs hk hz he hs i hi
      obtain ⟨xs, h1, -, h3, h4⟩ := face_new hk hz he hs (by omega)
      by_cases h5 : s = .left
      · rcases Nat.eq_zero_or_pos i with rfl | h6
        · have := (List.getElem?_eq_some_iff.1 h3).1
          simp only [newAt, h5, ite_true] at this; omega
        · have := h4 (runs.length - 2 - i) (by omega)
          rw [List.getElem?_eq_getElem (by omega)] at this
          have := (List.getElem?_eq_some_iff.1 this.symm).1
          simp only [newAt, h5, ite_true] at this; omega
      · rcases Nat.lt_or_ge i (runs.length - 2) with h6 | h6
        · have := h4 i h6
          rw [List.getElem?_eq_getElem (by omega)] at this
          have := (List.getElem?_eq_some_iff.1 this.symm).1
          simpa only [newAt, h5, ite_false] using this
        · have := (List.getElem?_eq_some_iff.1 h3).1
          simp only [newAt, h5, ite_false] at this; omega
    refine ⟨?_, fun hc => ?_, fun s' r' h i hi => ?_⟩
    · have h0 := hv.2.2.1
      rcases Nat.lt_or_ge runs.length 2 with h3 | h3
      · -- a ring with one outer edge
        have one : ∀ {x : PalmSample} {z e s runs}, IsPeelEvent x.2.1 z e → e.step = .face s runs → runs.length < 2 →
            e.after.frame = z.frame.replace s (z.frame.sideList s).dropLast ((z.frame.sideList s).getLast?.getD 0) ∧ (z.frame.sideList s) ≠ [] := by
          intro x z e s runs hv hs h3
          obtain ⟨-, -, h1, -, h4⟩ := hv
          rcases e with ⟨step, inst, C, Z⟩
          dsimp only at hs h1 h4 ⊢
          subst hs
          cases inst with
          | bridge => cases h4
          | face s' m xs co =>
            obtain ⟨rfl, rfl, -⟩ := h4
            change faceSlots _ _ _ _ _ = _ at h1
            rw [P160.face_eq] at h1
            split_ifs at h1 with q1 q2 q3 q4
            · obtain ⟨u, hu, h1⟩ := Option.bind_eq_some_iff.1 h1
              split_ifs at h1
              rw [← Option.some.inj h1, hu]
              exact ⟨rfl, fun h => by rw [h] at hu; cases hu⟩
            · omega
        obtain ⟨o1, o2⟩ := one hv h1 h3
        obtain ⟨o1', o2'⟩ := one hv' h2 (hr ▸ h3)
        rw [o1, o1', hf, P1980.replace_map, P1980.side_map, List.getLast?_map, List.map_dropLast]
        congr 1
        rw [List.getLast?_eq_some_getLast o2]; rfl
      · obtain ⟨xs, l1, l2, l3, l4⟩ := face_new hk hz he h1 h3
        obtain ⟨xs', l1', l2', l3', l4'⟩ := face_new hk' hz' he' h2 (hr ▸ h3)
        rw [hr] at l1' l3' l4'
        have hat : ∀ j ≤ runs.length - 2, newAt s runs.length j + 1 < runs.length := fun j hj => by unfold newAt; split_ifs <;> omega
        have hact : e'.after.frame.active = φ e.after.frame.active := hnew _ (hat _ le_rfl) _ _ l3 l3'
        have hxs : xs' = xs.map φ := map_eq (by omega) fun i hi v v' g g' => by
          rw [l4 i (by omega)] at g
          rw [l4' i (by omega)] at g'
          exact hnew _ (hat i (by omega)) _ _ g g'
        rw [l2, l2', hact, hf, hxs, P1980.replace_map, P1980.side_map, List.map_append]
    · refine map_eq ?_ fun i hi v v' g g' => ?_
      · rw [cl hv, cl hv', hc, h1]
      · exact hφ (a, some t, true, i) ⟨ha, by simp⟩ v v' ⟨z, e, s, runs, hz, he, h1, by simpa using g⟩ ⟨z', e', s, runs', hz', he', h2, by simpa using g'⟩
    · cases h
      rw [List.getElem?_eq_getElem (hlenB hk hz he h1 i hi), List.getElem?_eq_getElem (hlenB hk' hz' he' h2 i (hr ▸ hi)), Option.map_some]
      exact congrArg some (hnew i hi _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _))

end CriticalFK.P1984
