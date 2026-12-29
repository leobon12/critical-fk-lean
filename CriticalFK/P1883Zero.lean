import CriticalFK.P1801Walk
import CriticalFK.P1804

/-! P1883: the position 0 of a source passes over (`zero_of`). Central slices and inner sides show it always. The outer side of a slice leaves it out iff the base
glued to the active slot lies in the slice, and the order of the slices is fixed (`same_low`). A sweep shows it iff its last active slot is new; this slot is the
head of the next operation of the caller (`next_op`, `head_at`), so it is an end and passes over (`end_pass`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1883
open I01 S08 P866 P1649 P872 P873 P1514 P1801
open P865 (firstAt firstAt_eq request_eq adm_of isRing Adm Chained Occurs rings mem_rings)
open P965 (sideLen innerBefore arc endOf)
open P1800 (labels port_mem)
open P1804 (st sp st_eq sp_eq)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j k v v' w a a' : ℕ} {n : S12.Address} {r : MosaicRequest}

/-! ### Ends pass over -/

theorem source_nodup (hN : P1629.Normal c) (hx : c.Realized x P m) {s : BoundaryPort} (hs : s ∈ prts c) (ho : s.2.1 = true) :
    (labels x P c.key.requests m s).Nodup := by
  obtain ⟨i, o, k⟩ := s
  obtain rfl : o = true := ho
  exact nodup_of (out_shape i k).sorted (P1793.source_once hx (cut_ex hN hx) i (port_shape hs).2)

/-- `P1801.near_end`, with the source only. -/
theorem end_pass {s q : BoundaryPort} (hN : P1629.Normal c) (hx : c.Realized x P m) (hs : s ∈ prts c) (ho : s.2.1 = true)
    (h1 : (v, a) ∈ chartInterface x P c.key.requests m s) (h2 : (v', a') ∈ chartInterface x' P' c.key.requests m' s) (h : Near c s x P m a x' P' m' a')
    {l : Bool} (he : endOf (labels x P c.key.requests m q) l = some v) : endOf (labels x' P' c.key.requests m' q) l = some v' := by
  have h3 := h q l
  unfold endAt at h3
  unfold labels at he ⊢
  rw [he, Option.bind_some, find_mem (source_nodup hN hx hs ho) h1] at h3
  simp only [Option.map_some] at h3
  rw [compare_eq_iff_eq.2 rfl] at h3
  cases h4 : endOf ((chartInterface x' P' c.key.requests m' q).map Prod.fst) l with
  | none => rw [h4] at h3; cases h3
  | some e =>
    rw [h4, Option.bind_some] at h3
    cases h5 : (chartInterface x' P' c.key.requests m' s).find? fun u => u.1 = e with
    | none => rw [h5] at h3; cases h3
    | some u =>
      rw [h5] at h3
      simp only [Option.map_some, Option.some.injEq] at h3
      have h6 : u.2 = a' := compare_eq_iff_eq.1 h3.symm
      obtain ⟨i, o, k⟩ := s
      obtain rfl : o = true := ho
      have h7 := at_pos (out_shape i k).sorted (List.mem_of_find?_eq_some h5) h2 h6
      have h8 : u.1 = e := by simpa using List.find?_some h5
      rw [← h8, h7]

/-- If the second sample shows a position 0 at all, then the partner stands there. -/
theorem zero_pass (hN : P1629.Normal c) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (hs : (i, true, k) ∈ prts c)
    (h1 : (v, 0) ∈ chartInterface x P c.key.requests m (i, true, k)) (h2 : (v', a') ∈ chartInterface x' P' c.key.requests m' (i, true, k))
    (h : Near c (i, true, k) x P m 0 x' P' m' a') (h0 : (w, 0) ∈ chartInterface x' P' c.key.requests m' (i, true, k)) : a' = 0 := by
  have h3 := end_pass hN hx hs rfl h1 h2 h (first_end h1)
  obtain rfl := Option.some.inj (h3.symm.trans (first_end h0))
  exact congrArg Prod.snd (once (source_nodup hN hx' hs rfl) h2 h0 rfl)

theorem zip_zero {S : List (ℕ × ℕ)} {l : List ℕ} (e : S = l.zipIdx) (h : (v, a) ∈ S) : ∃ w, (w, 0) ∈ S := by
  subst e
  cases l with
  | nil => simp at h
  | cons y l => exact ⟨y, by simp [List.zipIdx_cons]⟩

/-! ### Slices -/

/-- The slices of one ring at one sample. -/
theorem slice_facts (A : Adm x P (P865.reqs c) m) (hi : i ∈ rings (P865.reqs c) n) {e s runs} (he : (mosaicTrace x n)[firstAt x P m (P865.reqs c) i]? = some e)
    (hs : e.step = .face s runs) : st x P m (P865.reqs c) i < sp x P m (P865.reqs c) i ∧ sp x P m (P865.reqs c) i ≤ runs.length := by
  obtain ⟨r, hr, h1, rfl⟩ := mem_rings.1 hi
  obtain ⟨-, e2, -, s2, runs2, -, he2, -, -, -, hs2, h3, h4, -⟩ := P865.ring_read h1 (A.valid i r hr)
  rw [← firstAt_eq hr, he] at he2
  cases he2
  cases hs.symm.trans hs2
  rw [st_eq hr, sp_eq hr]; exact ⟨h3, h4⟩

theorem slice_apart (A : Adm x P (P865.reqs c) m) (hi : i ∈ rings (P865.reqs c) n) (hj : j ∈ rings (P865.reqs c) n) (hij : i ≠ j)
    (hf : firstAt x P m (P865.reqs c) i = firstAt x P m (P865.reqs c) j) :
    sp x P m (P865.reqs c) i ≤ st x P m (P865.reqs c) j ∨ sp x P m (P865.reqs c) j ≤ st x P m (P865.reqs c) i := by
  obtain ⟨r, hr, h1, h2⟩ := mem_rings.1 hi
  obtain ⟨r', hr', h1', h2'⟩ := mem_rings.1 hj
  have := (P865.compete A.toFine hr' h1' hr (h2.trans h2'.symm) hij).2.2 h1 (by rw [← firstAt_eq hr, ← firstAt_eq hr', hf])
  rw [st_eq hr, st_eq hr', sp_eq hr, sp_eq hr']
  exact this.symm

/-- The slice with the base 0 of a ring is the same in all realizations, and the one with the last base. -/
theorem same_low (hS : Steady c) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (hi : i ∈ rings (P865.reqs c) n)
    {e s runs} (he : (mosaicTrace x n)[firstAt x P m (P865.reqs c) i]? = some e) (hs : e.step = .face s runs)
    {e' s' runs'} (he' : (mosaicTrace x' n)[firstAt x' P' m' (P865.reqs c) i]? = some e') (hs' : e'.step = .face s' runs') :
    (st x' P' m' (P865.reqs c) i = 0 → st x P m (P865.reqs c) i = 0) ∧
      (sp x' P' m' (P865.reqs c) i = runs'.length → sp x P m (P865.reqs c) i = runs.length) := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  have A' : Adm x' P' (P865.reqs c) m' := adm_of hx'.1
  have W := hS.1 _ _ _ _ _ _ hx hx'
  obtain ⟨f1, f2⟩ := slice_facts A hi he hs
  obtain ⟨f1', f2'⟩ := slice_facts A' hi he' hs'
  have other : ∀ o < runs.length, ∃ j ∈ rings (P865.reqs c) n, firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i ∧
      st x P m (P865.reqs c) j ≤ o ∧ o < sp x P m (P865.reqs c) j := by
    intro o ho
    obtain ⟨j, r, hj, h1, h2, h3, h4, h5⟩ := P865.ring_full A hi he hs ho
    exact ⟨j, mem_rings.2 ⟨r, hj, h1, h2⟩, h3, by rwa [st_eq hj], by rwa [sp_eq hj]⟩
  have same : ∀ {j}, j ∈ rings (P865.reqs c) n → firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i →
      (st x P m (P865.reqs c) j < st x P m (P865.reqs c) i ↔ st x' P' m' (P865.reqs c) j < st x' P' m' (P865.reqs c) i) ∧
      (st x P m (P865.reqs c) i < st x P m (P865.reqs c) j ↔ st x' P' m' (P865.reqs c) i < st x' P' m' (P865.reqs c) j) := fun hj h => P1804.same_start W hi hj h
  constructor
  · intro h0
    by_contra h
    obtain ⟨j, hj, h1, h2, -⟩ := other 0 (by omega)
    have := (same hj h1).1.1 (by omega)
    omega
  · intro h0
    by_contra h
    obtain ⟨j, hj, h1, h2, h3⟩ := other (runs.length - 1) (by omega)
    have hij : i ≠ j := by rintro rfl; omega
    have h4 := slice_apart A hi hj hij h1.symm
    have h5 := (same hj h1).2.1 (by obtain ⟨g1, g2⟩ := slice_facts A hj (h1 ▸ he) hs; omega)
    have h6 := (P1804.same_first W hi hj).1 h1
    have h7 := slice_apart A' hi hj hij h6.symm
    obtain ⟨g1, g2⟩ := slice_facts A' hj (h6 ▸ he') hs'
    omega

theorem ring_zero (hS : Steady c) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true)
    (h1 : (v, 0) ∈ chartInterface x P c.key.requests m (i, true, 0)) : ∃ w, (w, 0) ∈ chartInterface x' P' c.key.requests m' (i, true, 0) := by
  have key : ∀ {x P m}, c.Realized x P m → ∃ z e s runs, (mosaicTrace x r.address)[firstAt x P m (P865.reqs c) i]? = some e ∧
      mosaicState x r.address (firstAt x P m (P865.reqs c) i) = some z ∧ e.step = .face s runs ∧ ∃ ρ, ρ ∉ e.after.disk.boundary ∧
      chartInterface x P c.key.requests m (i, true, 0) = ((((List.range' (P1648.low0 s runs.length (st x P m (P865.reqs c) i) (sp x P m (P865.reqs c) i))
        (sp x P m (P865.reqs c) i - st x P m (P865.reqs c) i)).map
          fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0).zipIdx).filter fun q => q.1 ∈ e.after.disk.boundary) := by
    intro x P m hx
    have hv := (adm_of hx.1).valid i r hi
    obtain ⟨z, e, s, runs, g1, -, g2, -, -, ⟨ρ, g3, g4⟩, -⟩ := P1648.face_read hi hr hv
    have hf : requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump i) = firstAt x P m (P865.reqs c) i := by
      simp [requestStep, (P865.jump_step hi (P865.ring_jump hr).1 hv).1]
    have k1 := g1.1
    have k2 := g1.2
    rw [hf] at k1 k2
    obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv (by rw [← firstAt_eq hi]; exact k2) g2
    refine ⟨z, e, s, runs, k2, k1, g2, ρ, g3, ?_⟩
    rw [g4, st_eq hi, sp_eq hi]
    erw [o1, o2]
    unfold P1648.low0
    split_ifs <;> rfl
  obtain ⟨z, e, s, runs, he, -, hs, ρ, hρ, h2⟩ := key hx
  obtain ⟨z', e', s', runs', he', hz', hs', ρ', -, h2'⟩ := key hx'
  have hm : i ∈ rings (P865.reqs c) r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
  obtain ⟨l1, l2⟩ := same_low hS hx hx' hm he hs he' hs'
  obtain ⟨f1, f2⟩ := slice_facts (adm_of hx.1) hm he hs
  obtain ⟨f1', f2'⟩ := slice_facts (adm_of hx'.1) hm he' hs'
  have hside := P1804.side_same hS hx hx' hi (P865.ring_jump hr).1 he he'
  rw [hs, hs'] at hside
  obtain rfl : s = s' := hside
  rw [h2, List.mem_filter] at h1
  obtain ⟨h3, h4⟩ := h1
  have h4 : v ∈ e.after.disk.boundary := by simpa using h4
  generalize st x P m (P865.reqs c) i = lo at *
  generalize sp x P m (P865.reqs c) i = hi0 at *
  generalize st x' P' m' (P865.reqs c) i = lo' at *
  generalize sp x' P' m' (P865.reqs c) i = hi' at *
  have h5 : P1648.low0 s runs.length lo hi0 ≠ 0 := by
    intro h0
    obtain ⟨d, hd⟩ : ∃ d, hi0 - lo = d + 1 := ⟨hi0 - lo - 1, by omega⟩
    rw [h0, hd, List.range'_succ, List.map_cons, List.zipIdx_cons] at h3
    rcases List.mem_cons.1 h3 with h3 | h3
    · simp only [ite_true, Prod.mk.injEq, and_true] at h3
      exact hρ (h3 ▸ h4)
    · have := List.le_snd_of_mem_zipIdx h3
      simp at this
  have h6 : P1648.low0 s runs'.length lo' hi' ≠ 0 ∧ P1648.low0 s runs'.length lo' hi' < runs'.length := by
    unfold P1648.low0 at h5 ⊢
    split_ifs at h5 ⊢
    · exact ⟨fun h => h5 (l1 h), by omega⟩
    · exact ⟨fun h => h5 (by have := l2 (by omega); omega), by omega⟩
  -- the boundary of the survivor is long
  have H := P1793.alive_step he'
  obtain ⟨d, hd⟩ := H.1
  obtain ⟨_, _, hpe, -, -, hw⟩ := step_data hd he'
  have hwv := H.valid hw
  obtain ⟨-, g1, -⟩ := P1647.face_eats hd H.2 hz' he' hs' (by omega)
  have hlen : runs'.length ≤ e'.after.disk.boundary.length := by
    obtain ⟨-, -, q, hq⟩ := hwv
    have := congrArg List.length hq
    simp only [SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this
    cases s <;> simp only [SlotFrame.sideList] at g1 <;> omega
  obtain ⟨d', hd'⟩ : ∃ d, hi' - lo' = d + 1 := ⟨hi' - lo' - 1, by omega⟩
  refine ⟨e'.after.disk.boundary[P1648.low0 s runs'.length lo' hi' - 1]'(by omega), ?_⟩
  rw [h2', List.mem_filter]
  refine ⟨?_, by simp⟩
  rw [hd', List.range'_succ, List.map_cons, List.zipIdx_cons, ite_eq_right h6.1, List.getElem?_eq_getElem (by omega)]
  exact List.mem_cons_self

/-! ### The next operation -/

theorem next_op {q : MosaicRequests} {T t u S J} (hC : Chained q n T S J) (hi : i ∈ S) (hq : q[i]? = some (.sweep n t u)) :
    T = u ∨ (∃ (j : ℕ) (u' : MosaicTime), q[j]? = some (MosaicRequest.sweep n u u')) ∨
      ∃ (j : ℕ) (r : MosaicRequest), u = .beforeJump j ∧ q[j]? = some r ∧ r.isJump = true ∧ r.address = n := by
  induction hC with
  | nil => cases hi
  | @sweep t1 u1 S J i1 _ h1 ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · cases hq.symm.trans h1; exact .inl rfl
    · rcases ih hi with rfl | h
      · exact .inr (.inl ⟨i1, u1, h1⟩)
      · exact .inr h
  | @jump S J i1 r h0 h1 h2 h3 ih =>
    rcases ih hi with h | h
    · exact .inr (.inr ⟨i1, r, h.symm, h1, h2, h3⟩)
    · exact .inr h

theorem fresh_head {z : PeelState (ST1.representative x.2.1.1.1)} {E : List ℕ} (hE : z.frame.active ∉ E) :
    ((((z.freshSides E)[0]?).getD []).map Prod.fst).head? = some z.frame.active := by
  change (((sideLabels z.frame .left).filter fun a => a.1 ∉ E).map Prod.fst).head? = _
  have e : sideLabels z.frame .left = (z.frame.active, 0) :: (z.frame.sideList .left).reverse.zipIdx 1 := by simp [sideLabels, List.zipIdx_cons]
  rw [e, List.filter_cons_of_pos (by simpa using hE)]; rfl

/-- The first label which a jump consumes is the active slot. -/
theorem jump_head (hx : c.Realized x P m) (hi : (P865.reqs c)[i]? = some r) (hj : r.isJump = true) :
    ∃ z, mosaicState x r.address (firstAt x P m (P865.reqs c) i) = some z ∧
      (((readMosaicPiece x P (P865.reqs c) m i r).holdsRoot → (labels x P c.key.requests m (i, false, 0)).head? = some z.frame.active)) ∧
      ∀ v, (labels x P c.key.requests m (i, false, 0)).head? = some v → v = z.frame.active := by
  obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hi hj ((adm_of hx.1).valid i r hi)
  have hE := P1802.active_out k2 k3
  have hh := fresh_head hE
  refine ⟨z, by rw [firstAt_eq hi]; exact k2, ?_⟩
  unfold labels
  rw [P1647.interface_eq x P hi]
  simp only [Bool.false_eq_true, ite_false]
  have ring : isRing r = true → (readMosaicPiece x P (P865.reqs c) m i r).inputs = if (readMosaicPiece x P (P865.reqs c) m i r).holdsRoot
      then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := fun hr => by
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl)
  have done : isRing r = true → ((readMosaicPiece x P (P865.reqs c) m i r).holdsRoot →
      ((((readMosaicPiece x P (P865.reqs c) m i r).inputs[0]?).getD []).map Prod.fst).head? = some z.frame.active) ∧
      ∀ v, ((((readMosaicPiece x P (P865.reqs c) m i r).inputs[0]?).getD []).map Prod.fst).head? = some v → v = z.frame.active := fun hr => by
    rw [ring hr]
    split_ifs with h
    · exact ⟨fun _ => hh, fun v hv => Option.some.inj (hv.symm.trans hh)⟩
    · exact ⟨fun h' => (h h').elim, fun v hv => by simp at hv⟩
  cases r with
  | bridge b ε =>
    have e1 : (readMosaicPiece x P (P865.reqs c) m i (.bridge b ε)).inputs =
        (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl
    have e2 : (((readMosaicPiece x P (P865.reqs c) m i (.bridge b ε)).inputs[0]?).getD []).map Prod.fst =
        (((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[0]?).getD []).map Prod.fst := by
      rw [e1]
      change List.map _ (List.map _ (List.filter _ _)) = _
      rw [List.map_map]; rfl
    have hh' := (congrArg List.head? e2).trans hh
    exact ⟨fun _ => hh', fun v hv => Option.some.inj (hv.symm.trans hh')⟩
  | face => exact done rfl
  | chunk => exact done rfl
  | _ => cases hj

/-- Some slice of a ring holds the root. -/
theorem root_slice (hx : c.Realized x P m) (hi : i ∈ rings (P865.reqs c) n) : ∃ j ∈ rings (P865.reqs c) n, ∃ r, (P865.reqs c)[j]? = some r ∧ r.address = n ∧
    r.isJump = true ∧ firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i ∧ (readMosaicPiece x P (P865.reqs c) m j r).holdsRoot := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨r0, h1, h2, rfl⟩ := mem_rings.1 hi
  obtain ⟨d, e, z, s, runs, hd, he, hz, -, -, hs, -⟩ := P865.ring_read h2 (A.valid i r0 h1)
  rw [← firstAt_eq h1] at he hz
  obtain ⟨z', hz', hpe, hex, -⟩ := step_data hd he
  cases hz.symm.trans hz'
  have h0 := P1514.runs_pos hd he hs
  obtain ⟨t, ht⟩ := P865.ring_letter hpe hex hs h0
  obtain ⟨-, ⟨p, -⟩, -⟩ := mem_iUnion₂.1 (ht ⟨P874.centre, rfl⟩)
  have hp : 0 < (facePanel x.2.1 z e).length := p.pos
  obtain ⟨ρ, -, HR⟩ := P1646.face_ring hpe.1.1 hs (P1172.event_face hpe hs) (P874.valid_pos hpe.1)
  obtain ⟨_, _, -, -, -, -, hlt, -⟩ := HR
  obtain ⟨j, r, hj, g1, g2, g3, g4, g5⟩ := P865.ring_full A hi he hs (hlt ⟨0, hp⟩ h0)
  refine ⟨j, mem_rings.2 ⟨r, hj, g1, g2⟩, r, hj, g2, (P865.ring_jump g1).1, g3, ?_⟩
  obtain ⟨z1, e1, q1, q2, q3, q4⟩ := P865.jump_before hj (P865.ring_jump g1).1 (A.valid j r hj)
  rw [← firstAt_eq hj, g3, g2] at q1 q2
  cases hz.symm.trans q1
  cases he.symm.trans q2
  have hpan : (readMosaicPiece x P (P865.reqs c) m j r).panel = facePanel x.2.1 z e :=
    P1312.panel_of (fun t u h => by rw [request_eq] at h; subst h; cases g1) q3 q4
  unfold MosaicPiece.holdsRoot
  rw [request_eq, hpan]
  cases r with
  | chunk => exact ⟨⟨0, hp⟩, rfl, g4, g5⟩
  | _ => trivial

/-- **The active slot after a sweep is the head of a consumer**, at every sample where this consumer is not empty. -/
theorem head_at (hN : P1629.Normal c) (hS : Steady c) (hx : c.Realized x P m) {t u} (hi : (P865.reqs c)[i]? = some (.sweep n t u)) {z}
    (hz : mosaicState x n (requestStep x P (P865.reqs c) m n u) = some z) :
    ∃ q : BoundaryPort, endOf (labels x P c.key.requests m q) false = some z.frame.active ∧ ∀ x' P' m', c.Realized x' P' m' → ∀ v,
      endOf (labels x' P' c.key.requests m' q) false = some v → IsA x' n (requestStep x' P' (P865.reqs c) m' n u) v := by
  have pos : ∀ {x P m}, c.Realized x P m → requestStep x P (P865.reqs c) m n t < requestStep x P (P865.reqs c) m n u := fun hx =>
    ((adm_of hx.1).valid i _ hi).2.2.2.2.2.1
  obtain ⟨S, J, ⟨i0, T, h0, hC⟩, hS', -⟩ := hN.form.chains n ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
  have jstep : ∀ {j r}, (P865.reqs c)[j]? = some r → r.isJump = true → r.address = n → ∀ {x P m}, c.Realized x P m →
      requestStep x P (P865.reqs c) m n (.beforeJump j) = firstAt x P m (P865.reqs c) j := fun hj hr ha x P m hx => by
    subst ha; simp [requestStep, (P865.jump_step hj hr ((adm_of hx.1).valid _ _ hj)).1]
  rcases next_op hC (hS' i t u hi) hi with rfl | ⟨j, u', hj⟩ | ⟨j, r, rfl, hj, hr, ha⟩
  · -- a terminal
    have key : ∀ {x P m}, c.Realized x P m → ∀ {z}, mosaicState x n (requestStep x P (P865.reqs c) m n T) = some z →
        endOf (labels x P c.key.requests m (i0, false, 0)) false = some z.frame.active := fun {x P m} hx {z} hz => by
      have e := stop_ports (x := x) (P := P) (m := m) h0 0 hz
      rw [ite_eq_right (fun h => by have h1 := pos hx; have h2 : requestStep x P (P865.reqs c) m n T = 0 := h.1; omega)] at e
      change (List.map _ _).head? = _
      rw [e]; rfl
    refine ⟨(i0, false, 0), key hx hz, fun x' P' m' hx' v hv => ?_⟩
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.1 ((adm_of hx'.1).valid i _ hi).2.2.1
    exact ⟨z', hz', Option.some.inj ((key hx' hz').symm.trans hv)⟩
  · -- a sweep
    have key : ∀ {x P m}, c.Realized x P m → ∀ {z}, mosaicState x n (requestStep x P (P865.reqs c) m n u) = some z →
        endOf (labels x P c.key.requests m (j, false, 0)) false = some z.frame.active := fun {x P m} hx {z} hz => by
      have hV := (adm_of hx.1).valid j _ hj
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
      have hw : mosaicState x n (requestStep x P (P865.reqs c) m n u') = some w := hw
      have hlt : requestStep x P (P865.reqs c) m n u < requestStep x P (P865.reqs c) m n u' := hV.2.2.2.2.2.1
      have hlen := P1374.state_length (by rw [hw]; rfl : (mosaicState x n (requestStep x P (P865.reqs c) m n u')).isSome)
      have H : Alive x n := P1793.alive_step (List.getElem?_eq_getElem (hlt.trans_le hlen))
      change (List.map _ _).head? = _
      rw [P1684.sweep_get hj 0 hz hw]
      exact fresh_head fun h => IsA.gone H hlt ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    refine ⟨(j, false, 0), key hx hz, fun x' P' m' hx' v hv => ?_⟩
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.1 ((adm_of hx'.1).valid i _ hi).2.2.1
    exact ⟨z', hz', Option.some.inj ((key hx' hz').symm.trans hv)⟩
  · -- a jump
    subst ha
    rw [jstep hj hr rfl hx] at hz
    by_cases hg : isRing r = true
    · have hm : j ∈ rings (P865.reqs c) r.address := mem_rings.2 ⟨r, hj, hg, rfl⟩
      obtain ⟨j', hj', r', g1, g2, g3, g4, g5⟩ := root_slice hx hm
      obtain ⟨z1, k1, k2, -⟩ := jump_head hx g1 g3
      rw [g4, g2] at k1
      cases hz.symm.trans k1
      refine ⟨(j', false, 0), k2 g5, fun x' P' m' hx' v hv => ?_⟩
      obtain ⟨z2, k3, -, k4⟩ := jump_head hx' g1 g3
      rw [jstep hj hr rfl hx', ← (P1804.same_first (hS.1 _ _ _ _ _ _ hx hx') hm hj').1 g4, ← g2]
      exact ⟨z2, k3, (k4 v hv).symm⟩
    · obtain ⟨z1, k1, k2, -⟩ := jump_head hx hj hr
      cases hz.symm.trans k1
      refine ⟨(j, false, 0), k2 ?_, fun x' P' m' hx' v hv => ?_⟩
      · unfold MosaicPiece.holdsRoot
        rw [request_eq]
        cases r <;> trivial
      · obtain ⟨z2, k3, -, k4⟩ := jump_head hx' hj hr
        rw [jstep hj hr rfl hx']
        exact ⟨z2, k3, (k4 v hv).symm⟩

theorem sweep_out (hx : c.Realized x P m) (hi : (P865.reqs c)[i]? = some (.sweep n t u)) (hk : k = 0 ∨ k = 1)
    (h : (v, a) ∈ chartInterface x P c.key.requests m (i, true, k)) :
    ∃ w, mosaicState x n (requestStep x P (P865.reqs c) m n u) = some w ∧ Alive x n ∧ (v, a) ∈ sideLabels w.frame (P1793.sd k) := by
  have hV := (adm_of hx.1).valid i _ hi
  obtain ⟨H, -⟩ := P1804.sweep_slot hi hV hk h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  refine ⟨w, hw, H, ?_⟩
  rw [P1648.port_read hi] at h
  have ho : (readMosaicPiece x P (P865.reqs c) m i (.sweep n t u)).outputs = w.freshSides z.disk.boundary := by
    simp only [MosaicPiece.outputs, request_eq, hz, hw]
  erw [ho] at h
  exact (P1793.fresh_mem hk h).1

/-- **The position 0 of a source passes over.** -/
theorem zero_of (hN : P1629.Normal c) (hS : Steady c) : Zero c := by
  rintro x P m x' P' m' hx hx' ⟨i, o, k⟩ hs (rfl : o = true) v v' a' h1 h2 h
  obtain ⟨hil, hk⟩ := port_shape hs
  obtain ⟨r, hi⟩ : ∃ r, (P865.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem hil⟩
  have pass : (∃ w, (w, 0) ∈ chartInterface x' P' c.key.requests m' (i, true, k)) → a' = 0 := fun ⟨w, hw⟩ => zero_pass hN hx hx' hs h1 h2 h hw
  have none : (readMosaicPiece x P (P865.reqs c) m i r).outputs = [] → a' = 0 := fun h0 => by
    rw [P1648.port_read hi] at h1
    erw [h0] at h1
    simp at h1
  have hV := (adm_of hx'.1).valid i r hi
  cases r with
  | fresh b => exact none (by unfold MosaicPiece.outputs; rw [request_eq])
  | bridge b ε => exact none (by unfold MosaicPiece.outputs; rw [request_eq])
  | terminal b t => exact none (by unfold MosaicPiece.outputs; rw [request_eq])
  | face b κ => exact ((hN.form.plain _ (List.mem_of_getElem? hi) b).2 κ rfl).elim
  | central t u =>
    obtain ⟨pair, hp⟩ := cut_ex hN hx'
    obtain ⟨-, -, g1, g2, -⟩ := P1648.central_read hi hV hp
    rcases hk with rfl | rfl
    · exact pass (zip_zero g1 h2)
    · exact pass (zip_zero g2 h2)
  | chunk n κ t u =>
    rcases hk with rfl | rfl
    · exact pass (ring_zero hS hx hx' hi rfl h1)
    · obtain ⟨_, _, _, _, -, -, -, -, -, -, g, -⟩ := P1648.face_read hi rfl hV
      exact pass (zip_zero g h2)
  | sweep n t u =>
    obtain ⟨w, hw, H, h3⟩ := sweep_out hx hi hk h1
    obtain ⟨w', hw', H', h3'⟩ := sweep_out hx' hi hk h2
    have hv : v = w.frame.active := by
      rcases P1649.mem_sideLabels.1 h3 with ⟨-, h4⟩ | ⟨g, h4, h5⟩
      · exact h4
      · have := (List.getElem?_eq_some_iff.1 h5).1; omega
    obtain ⟨q, h4, h5⟩ := head_at hN hS hx hi hw
    have h6 := h5 _ _ _ hx' _ (end_pass hN hx hs rfl h1 h2 h (q := q) (l := false) (hv ▸ h4))
    rcases P1649.mem_sideLabels.1 h3' with ⟨h7, -⟩ | ⟨g, -, h7⟩
    · exact h7
    · exact (On.not_a H' ⟨w', hw', h7⟩ h6).elim

end CriticalFK.P1883
#print axioms CriticalFK.P1883.zero_of
