import CriticalFK.P2070Close
import CriticalFK.P1883Zero

/-! P2070: `ZeroStep`, i.e. `P1883.zero_of` for two codes; and the slices of one ring in both codes (`ring_mate`, `first_two`, `start_two`, `side_two`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P866 P1649 P872 P873 P1514
open P1801 (prts port_shape first_end once out_shape)
open P865 (firstAt firstAt_eq request_eq adm_of isRing Adm Occurs rings mem_rings)
open P965 (endOf)
open P1800 (labels)
open P1804 (st sp st_eq sp_eq st_slice first_eq)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j k v v' w a a' : ℕ} {n n' : S12.Address} {r r' : MosaicRequest}

/-! ### One ring in both codes -/

theorem ring_moves (h : isRing r = true) : moves r = true := by cases r <;> simp_all [isRing, moves]

theorem ring_mate (K : Kin c c') (hM : Mate c c' n n') (hi : i ∈ rings (P865.reqs c) n) : i ∈ rings (P865.reqs c') n' := by
  obtain ⟨r, hr, h1, h2⟩ := mem_rings.1 hi
  obtain ⟨r', k1, k2, -⟩ := form_get K.form hr
  exact mem_rings.2 ⟨r', k1, ring_same k2 h1, (mate_inj K.form (mate_address K.form hr k1) hM).1 h2⟩

theorem order_two (W : P1995.TwinWalk c x P m c' x' P' m') (hi : (P865.reqs c)[i]? = some r) (hj : (P865.reqs c)[j]? = some r') (h1 : moves r = true) (h2 : moves r' = true) (h : r.address = r'.address) :
    (firstAt x P m (P865.reqs c) j < firstAt x P m (P865.reqs c) i ↔ firstAt x' P' m' (P865.reqs c') j < firstAt x' P' m' (P865.reqs c') i) ∧
    (firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i ↔ firstAt x' P' m' (P865.reqs c') j = firstAt x' P' m' (P865.reqs c') i) := by
  have a1 := W.order i j r r' hi hj h1 h2 h
  have a2 := W.order j i r' r hj hi h2 h1 h.symm
  simp only [first_eq]
  omega

theorem first_two (W : P1995.TwinWalk c x P m c' x' P' m') (hi : i ∈ rings (P865.reqs c) n) (hj : j ∈ rings (P865.reqs c) n) :
    firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i ↔ firstAt x' P' m' (P865.reqs c') j = firstAt x' P' m' (P865.reqs c') i := by
  obtain ⟨r, hr, h1, h2⟩ := mem_rings.1 hi
  obtain ⟨r', hr', h1', h2'⟩ := mem_rings.1 hj
  exact (order_two W hr hr' (ring_moves h1) (ring_moves h1') (h2.trans h2'.symm)).2

theorem start_two (W : P1995.TwinWalk c x P m c' x' P' m') (hi : i ∈ rings (P865.reqs c) n) (hj : j ∈ rings (P865.reqs c) n) (h : firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i) :
    (st x P m (P865.reqs c) j < st x P m (P865.reqs c) i ↔ st x' P' m' (P865.reqs c') j < st x' P' m' (P865.reqs c') i) ∧
    (st x P m (P865.reqs c) i < st x P m (P865.reqs c) j ↔ st x' P' m' (P865.reqs c') i < st x' P' m' (P865.reqs c') j) := by
  obtain ⟨r, hr, h1, h2⟩ := mem_rings.1 hi
  obtain ⟨r', hr', h1', h2'⟩ := mem_rings.1 hj
  rw [first_eq, first_eq] at h
  have a1 := W.ring i j r r' hr hr' (P865.chunk_of_ring h1) (P865.chunk_of_ring h1') (by rw [ring_moves h1, ring_moves h1']) (h2.trans h2'.symm) h.symm
  have a2 := W.ring j i r' r hr' hr (P865.chunk_of_ring h1') (P865.chunk_of_ring h1) (by rw [ring_moves h1, ring_moves h1']) (h2'.trans h2.symm) h
  simp only [st_slice]
  omega

theorem side_two (W : P1995.TwinWalk c x P m c' x' P' m') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hi : (P865.reqs c)[i]? = some r) (hi' : (P865.reqs c')[i]? = some r')
    (hr : r.isJump = true) (hr' : r'.isJump = true) {e : PeelEvent (ST1.representative x.2.1.1.1)} {e' : PeelEvent (ST1.representative x'.2.1.1.1)}
    (he : (mosaicTrace x r.address)[firstAt x P m (P865.reqs c) i]? = some e) (he' : (mosaicTrace x' r'.address)[firstAt x' P' m' (P865.reqs c') i]? = some e') : e.step.side = e'.step.side := by
  obtain ⟨e1, h1, -, h2⟩ := P1804.jump_event hx hi hr
  obtain ⟨e2, h3, -, h4⟩ := P1804.jump_event hx' hi' hr'
  cases he.symm.trans h2
  cases he'.symm.trans h4
  have := W.side i r hi hr
  rw [h1, h3] at this
  simpa using this

/-- The slice with the base 0 of a ring is the same in all realizations of both codes, and the one with the last base. -/
theorem same_low2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hM : Mate c c' n n') (hi : i ∈ rings (P865.reqs c) n)
    {e s runs} (he : (mosaicTrace x n)[firstAt x P m (P865.reqs c) i]? = some e) (hs : e.step = .face s runs)
    {e' s' runs'} (he' : (mosaicTrace x' n')[firstAt x' P' m' (P865.reqs c') i]? = some e') (hs' : e'.step = .face s' runs') :
    (st x' P' m' (P865.reqs c') i = 0 → st x P m (P865.reqs c) i = 0) ∧
      (sp x' P' m' (P865.reqs c') i = runs'.length → sp x P m (P865.reqs c) i = runs.length) := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  have A' : Adm x' P' (P865.reqs c') m' := adm_of hx'.1
  have W := K.walk _ _ _ _ _ _ hx hx'
  obtain ⟨f1, f2⟩ := P1883.slice_facts A hi he hs
  obtain ⟨f1', f2'⟩ := P1883.slice_facts A' (ring_mate K hM hi) he' hs'
  have other : ∀ o < runs.length, ∃ j ∈ rings (P865.reqs c) n, firstAt x P m (P865.reqs c) j = firstAt x P m (P865.reqs c) i ∧
      st x P m (P865.reqs c) j ≤ o ∧ o < sp x P m (P865.reqs c) j := by
    intro o ho
    obtain ⟨j, r, hj, h1, h2, h3, h4, h5⟩ := P865.ring_full A hi he hs ho
    exact ⟨j, mem_rings.2 ⟨r, hj, h1, h2⟩, h3, by rwa [st_eq hj], by rwa [sp_eq hj]⟩
  constructor
  · intro h0
    by_contra h
    obtain ⟨j, hj, h1, h2, -⟩ := other 0 (by omega)
    have := (start_two W hi hj h1).1.1 (by omega)
    omega
  · intro h0
    by_contra h
    obtain ⟨j, hj, h1, h2, h3⟩ := other (runs.length - 1) (by omega)
    have hij : i ≠ j := by rintro rfl; omega
    have h4 := P1883.slice_apart A hi hj hij h1.symm
    have h5 := (start_two W hi hj h1).2.1 (by obtain ⟨g1, g2⟩ := P1883.slice_facts A hj (h1 ▸ he) hs; omega)
    have h6 := (first_two W hi hj).1 h1
    have h7 := P1883.slice_apart A' (ring_mate K hM hi) (ring_mate K hM hj) hij h6.symm
    obtain ⟨g1, g2⟩ := P1883.slice_facts A' (ring_mate K hM hj) (h6 ▸ he') hs'
    omega

/-! ### The position 0 of a source -/

/-- If the second sample shows a position 0 at all, then the partner stands there. -/
theorem zero_pass2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hs : (i, true, k) ∈ prts c)
    (h1 : (v, 0) ∈ chartInterface x P c.key.requests m (i, true, k)) (h2 : (v', a') ∈ chartInterface x' P' c'.key.requests m' (i, true, k))
    (h : Near2 c x P m c' x' P' m' (i, true, k) 0 a') (h0 : (w, 0) ∈ chartInterface x' P' c'.key.requests m' (i, true, k)) : a' = 0 := by
  have h3 := near_end2 K hx hx' hs rfl h1 h2 h (first_end h1)
  obtain rfl := Option.some.inj (h3.symm.trans (first_end h0))
  exact congrArg Prod.snd (once ((K.once' _ _ _ hx').nodup _ (K_mem K hs)) h2 h0 rfl)

/-- The outer interface of a slice. -/
theorem ring_out (hx : c.Realized x P m) (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) : ∃ z e s runs, (mosaicTrace x r.address)[firstAt x P m (P865.reqs c) i]? = some e ∧
      mosaicState x r.address (firstAt x P m (P865.reqs c) i) = some z ∧ e.step = .face s runs ∧ ∃ ρ, ρ ∉ e.after.disk.boundary ∧
      chartInterface x P c.key.requests m (i, true, 0) = ((((List.range' (P1648.low0 s runs.length (st x P m (P865.reqs c) i) (sp x P m (P865.reqs c) i))
        (sp x P m (P865.reqs c) i - st x P m (P865.reqs c) i)).map
          fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0).zipIdx).filter fun q => q.1 ∈ e.after.disk.boundary) := by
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

theorem ring_zero2 (K : Kin c c') (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (hi : (P865.reqs c)[i]? = some r) (hi' : (P865.reqs c')[i]? = some r') (hr : isRing r = true) (hr' : isRing r' = true)
    (h1 : (v, 0) ∈ chartInterface x P c.key.requests m (i, true, 0)) : ∃ w, (w, 0) ∈ chartInterface x' P' c'.key.requests m' (i, true, 0) := by
  obtain ⟨z, e, s, runs, he, -, hs, ρ, hρ, h2⟩ := ring_out hx hi hr
  obtain ⟨z', e', s', runs', he', hz', hs', ρ', -, h2'⟩ := ring_out hx' hi' hr'
  have hm : i ∈ rings (P865.reqs c) r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
  have hm' : i ∈ rings (P865.reqs c') r'.address := mem_rings.2 ⟨r', hi', hr', rfl⟩
  obtain ⟨l1, l2⟩ := same_low2 K hx hx' (mate_address K.form hi hi') hm he hs he' hs'
  obtain ⟨f1, f2⟩ := P1883.slice_facts (adm_of hx.1) hm he hs
  obtain ⟨f1', f2'⟩ := P1883.slice_facts (adm_of hx'.1) hm' he' hs'
  have hside := side_two (K.walk _ _ _ _ _ _ hx hx') hx hx' hi hi' (P865.ring_jump hr).1 (P865.ring_jump hr').1 he he'
  rw [hs, hs'] at hside
  obtain rfl : s = s' := hside
  rw [h2, List.mem_filter] at h1
  obtain ⟨h3, h4⟩ := h1
  have h4 : v ∈ e.after.disk.boundary := by simpa using h4
  generalize st x P m (P865.reqs c) i = lo at *
  generalize sp x P m (P865.reqs c) i = hi0 at *
  generalize st x' P' m' (P865.reqs c') i = lo' at *
  generalize sp x' P' m' (P865.reqs c') i = hi2 at *
  have h5 : P1648.low0 s runs.length lo hi0 ≠ 0 := by
    intro h0
    obtain ⟨d, hd⟩ : ∃ d, hi0 - lo = d + 1 := ⟨hi0 - lo - 1, by omega⟩
    rw [h0, hd, List.range'_succ, List.map_cons, List.zipIdx_cons] at h3
    rcases List.mem_cons.1 h3 with h3 | h3
    · simp only [ite_true, Prod.mk.injEq, and_true] at h3
      exact hρ (h3 ▸ h4)
    · have := List.le_snd_of_mem_zipIdx h3
      simp at this
  have h6 : P1648.low0 s runs'.length lo' hi2 ≠ 0 ∧ P1648.low0 s runs'.length lo' hi2 < runs'.length := by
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
  obtain ⟨d', hd'⟩ : ∃ d, hi2 - lo' = d + 1 := ⟨hi2 - lo' - 1, by omega⟩
  refine ⟨e'.after.disk.boundary[P1648.low0 s runs'.length lo' hi2 - 1]'(by omega), ?_⟩
  rw [h2', List.mem_filter]
  refine ⟨?_, by simp⟩
  rw [hd', List.range'_succ, List.map_cons, List.zipIdx_cons, ite_eq_right h6.1, List.getElem?_eq_getElem (by omega)]
  exact List.mem_cons_self

end CriticalFK.P2070
