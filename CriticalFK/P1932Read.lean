import CriticalFK.P1885Place
import CriticalFK.P1883
import CriticalFK.P1884Birth

/-! P1932: `P1885.Gap1`, neighbours stay neighbours. This file: the positions in a source port have no gaps (`cont`), so neighbours have the positions a, a+1 (`suc_pos`); and two
neighbours of a port of an operation are neighbours on the boundary when they are made (`sweep_adj`, `ring_adj`). One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1932
open I01 S08 P866 P1649 P872 P873 P1514 P1801 P1884 P1885
open P965 (endOf sideLen innerBefore)
open P1800 (labels)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq isRing ring_jump)

variable {c : FiniteChartCode} {A : Smp c} {v w a d k T p q : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

/-- Two slots at neighbouring places of the boundary, read around. -/
theorem adj_state (H : Alive x n) {z} (hz : mosaicState x n T = some z) {α : ℕ} (hα : z.disk.boundary[α]? = some z.frame.active)
    (hv : z.disk.boundary[p]? = some v) (hw : z.disk.boundary[p + 1]? = some w) : Adj x n T v w := by
  have hval := H.valid hz
  obtain ⟨hL, hS, t, ht, ht'⟩ := P1648.slot_place hval hα
  have hB := P656.boundary_nodup _ hval.1
  have inj : ∀ {p q v}, z.disk.boundary[p]? = some v → z.disk.boundary[q]? = some v → p = q := fun h h' => by
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 h'
    exact hB.getElem_inj_iff.1 (a2.trans b2.symm)
  have eL : sideLen x n T .left = z.frame.left.length := sideLen_eq hz .left
  have eR : sideLen x n T .right = z.frame.right.length := sideLen_eq hz .right
  have key : ∀ {p v}, z.disk.boundary[p]? = some v → (p = α ∧ IsA x n T v) ∨ ∃ y : ℤ, -(z.frame.left.length : ℤ) ≤ y ∧ y ≤ z.frame.right.length ∧ Cd x n T y v ∧
      ((p : ℤ) = α + z.frame.left.length + 1 + y ∨ (p : ℤ) = α + z.frame.left.length + 1 + y - z.disk.boundary.length ∨
        (p : ℤ) = α + z.frame.left.length + 1 + y + z.disk.boundary.length ∨ (p : ℤ) = α + z.frame.left.length + 1 + y - 2 * z.disk.boundary.length) := by
    intro p v h
    rcases (mem_boundary hval).1 (List.mem_of_getElem? h) with rfl | rfl | ⟨σ, g, hg⟩
    · exact .inl ⟨inj h hα, z, hz, rfl⟩
    · refine .inr ⟨0, by omega, by omega, .inl ⟨rfl, z, hz, rfl⟩, ?_⟩
      have := inj h ht; omega
    · obtain ⟨p', h1, h2⟩ := hS σ g v hg
      obtain rfl := inj h h1
      have hl := (List.getElem?_eq_some_iff.1 hg).1
      cases σ with
      | left =>
        simp only [SlotFrame.sideList, P1648.sg] at h2 hl
        exact .inr ⟨-(g + 1), by omega, by omega, .inr (.inl ⟨g, ⟨z, hz, hg⟩, rfl⟩), by omega⟩
      | right =>
        simp only [SlotFrame.sideList, P1648.sg] at h2 hl
        exact .inr ⟨g + 1, by omega, by omega, .inr (.inr (.inl ⟨g, ⟨z, hz, hg⟩, rfl⟩)), by omega⟩
  have l1 := (List.getElem?_eq_some_iff.1 hw).1
  have l2 := (List.getElem?_eq_some_iff.1 hα).1
  rcases key hv with ⟨h1, h2⟩ | ⟨y, h1, h2, h3, h4⟩ <;> rcases key hw with ⟨g1, g2⟩ | ⟨y', g1, g2, g3, g4⟩
  · omega
  · refine ⟨-((sideLen x n T .left : ℤ) + 1), .inr (.inr (.inr ⟨h2, .inl rfl⟩)), ?_⟩
    rwa [show -((sideLen x n T .left : ℤ) + 1) + 1 = y' by omega]
  · refine ⟨y, h3, .inr (.inr (.inr ⟨g2, .inr ?_⟩))⟩
    omega
  · refine ⟨y, h3, ?_⟩
    rwa [show y + 1 = y' by omega]

/-- What a sweep makes. -/
theorem sweep_port (A : Smp c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) : ∃ z w, mosaicState A.x n (A.T i) = some z ∧ mosaicState A.x n (A.U i) = some w ∧
    A.I (i, true, k) = (sideLabels w.frame (sd k)).filter fun a => a.1 ∉ z.disk.boundary := by
  obtain ⟨-, -, ⟨z, hz⟩, ⟨w, hw⟩⟩ := h.states A
  obtain ⟨hi, rfl, -⟩ := h
  refine ⟨z, w, hz, hw, ?_⟩
  cases r with
  | sweep a t u =>
    have s1 : (readMosaicPiece A.x A.P (P865.reqs c) A.m i (.sweep a t u)).before = some z := by rw [show A.T i = _ from firstAt_eq hi] at hz; exact hz
    have s2 : (readMosaicPiece A.x A.P (P865.reqs c) A.m i (.sweep a t u)).after = some w := by rw [show A.U i = _ from lastAt_eq hi] at hw; exact hw
    unfold Smp.I
    rw [P1648.port_read hi]
    simp only [ite_true, MosaicPiece.outputs, request_eq, s1, s2]
    rcases hk with rfl | rfl <;> rfl
  | _ => cases hr

theorem sweep_cd (A : Smp c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) (hv : (v, d) ∈ A.I (i, true, k)) :
    Cd A.x n (A.U i) (if k = 0 then -((sideLen A.x n (A.U i) .left : ℤ) + 1) + d else (sideLen A.x n (A.U i) .right : ℤ) + 1 - d) v := by
  obtain ⟨z, w, -, hw, e⟩ := sweep_port A h hr hk
  rw [e] at hv
  rcases mem_sideLabels.1 (List.mem_filter.1 hv).1 with ⟨rfl, rfl⟩ | ⟨g, h1, h2⟩
  · refine .inr (.inr (.inr ⟨⟨w, hw, rfl⟩, ?_⟩))
    rcases hk with rfl | rfl <;> simp
  · have e1 := sideLen_eq hw (sd k)
    rcases hk with rfl | rfl
    · refine .inr (.inl ⟨g, ⟨w, hw, h2⟩, ?_⟩)
      change sideLen A.x n (A.U i) .left = _ at e1
      rw [ite_eq_left rfl, e1]; omega
    · refine .inr (.inr (.inl ⟨g, ⟨w, hw, h2⟩, ?_⟩))
      change sideLen A.x n (A.U i) .right = _ at e1
      rw [ite_eq_right one_ne_zero, e1]; omega

theorem sweep_cont (A : Smp c) (h : Op c n i r) (hr : r.isSweep = true) (hk : k = 0 ∨ k = 1) {u : ℕ} (hu : (u, d) ∈ A.I (i, true, k)) (had : a < d) :
    ∃ t, (t, a + 1) ∈ A.I (i, true, k) := by
  obtain ⟨H, hlt, hT, -⟩ := h.states A
  obtain ⟨z, w, hz, hw, e⟩ := sweep_port A h hr hk
  rw [e] at hu ⊢
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
  rcases mem_sideLabels.1 h1 with ⟨rfl, -⟩ | ⟨g, h3, h4⟩
  · omega
  have hl : g + (d - (a + 1)) < (w.frame.sideList (sd k)).length := by omega
  refine ⟨_, List.mem_filter.2 ⟨mem_sideLabels.2 (.inr ⟨g + (d - (a + 1)), by omega, List.getElem?_eq_getElem hl⟩), ?_⟩⟩
  have o1 := (On.old H hlt.le hT ⟨w, hw, h4⟩).1.not.1 (by rintro ⟨z', k1, k2⟩; cases hz.symm.trans k1; simp only [decide_eq_true_eq] at h2; exact h2 k2)
  have o2 := (On.old H hlt.le hT ⟨w, hw, List.getElem?_eq_getElem hl⟩).1.not.2 (by omega)
  simp only [decide_eq_true_eq]
  exact fun k2 => o2 ⟨z, hz, k2⟩

/-- **The outer side of a slice**: its labels are the slots at consecutive places of the boundary after the ring. -/
theorem ring_port (A : Smp c) (h : Op c n j r) (hr : isRing r = true) (hv : (v, a) ∈ A.I (j, true, 0)) :
    ∃ (w : PeelState (ST1.representative A.x.2.1.1.1)) (α lo N : ℕ), mosaicState A.x n (A.U j) = some w ∧ w.disk.boundary[α]? = some w.frame.active ∧ (∀ t ∈ A.L (j, true, 0), t ∈ w.disk.boundary) ∧
      ∀ k d, P1647.Rel w.disk.boundary (A.I (j, true, 0)) k d ↔ max (lo : ℤ) 1 - 1 ≤ k ∧ k < (lo : ℤ) + N - 1 ∧ d = 1 - (lo : ℤ) + 1 * k := by
  have hU := jump_U A h (ring_jump hr).1
  obtain ⟨hi, rfl, -⟩ := h
  have hV := A.valid hi
  obtain ⟨z, e, s, runs, h1, -, h3, h4, h5, ⟨ρ, h6, h7⟩, -⟩ := P1648.face_read hi hr hV
  have hf : A.T j = requestStep A.x A.P (mosaicRequests c.key.requests) A.m r.address (.beforeJump j) := by
    have h9 : designatedStep A.x A.P (mosaicRequests c.key.requests) A.m r.address j = _ := (P865.jump_step hi (ring_jump hr).1 hV).1
    simp only [Smp.T, requestStep, h9, Option.getD_some]
  have hz := h1.1
  have he := h1.2
  rw [← hf] at hz he
  have H := P1793.alive_step he
  obtain ⟨c1, hc⟩ := H.1
  obtain ⟨z', hz', hpe, -, -, hw⟩ := step_data hc he
  cases hz.symm.trans hz'
  have hN : 2 ≤ runs.length := by
    by_contra hN
    unfold Smp.I at hv
    rw [h7, List.mem_filter, List.mem_zipIdx_iff_getElem?] at hv
    obtain ⟨g1, g2⟩ := hv
    have g2 : v ∈ e.after.disk.boundary := by simpa using g2
    have e1 : ⌊(runs.length : ℝ) * (cuts A.m r).1⌋₊ = 0 := by omega
    have e2 : ⌊(runs.length : ℝ) * (cuts A.m r).2⌋₊ = runs.length := by omega
    rw [e1, e2] at g1
    simp only [Nat.sub_self, Nat.sub_zero, ite_self] at g1
    obtain ⟨g3, g4⟩ := P1648.get_range.1 g1
    rw [ite_eq_left (by omega)] at g4
    exact h6 (g4 ▸ g2)
  obtain ⟨-, -, g3, -, g5, g6⟩ := P1648.outer_one hi hr hV hc H.2 h1 h3 hN (H.valid hw) hpe
  exact ⟨e.after, _, _, _, by rw [hU]; exact hw, g3, fun t ht => (g6 t ht).1, g5⟩

theorem ring_place (A : Smp c) (h : Op c n j r) (hr : isRing r = true) (hv : (v, a) ∈ A.I (j, true, 0)) (hw : (w, a + 1) ∈ A.I (j, true, 0)) : Adj A.x n (A.U j) v w := by
  obtain ⟨z, α, lo, N, h1, h2, h3, h4⟩ := ring_port A h hr hv
  have H := (h.states A).1
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (h3 v (lab hv))
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (h3 w (lab hw))
  have a1 := (h4 p a).1 ⟨p, v, a, rfl, rfl, hp, hv⟩
  have a2 := (h4 q (a + 1 : ℕ)).1 ⟨q, w, a + 1, rfl, rfl, hq, hw⟩
  obtain rfl : q = p + 1 := by omega
  exact adj_state H h1 h2 hp hq

theorem ring_cont (A : Smp c) (h : Op c n j r) (hr : isRing r = true) {u : ℕ} (hv : (v, a) ∈ A.I (j, true, 0)) (hu : (u, d) ∈ A.I (j, true, 0)) (had : a < d) :
    ∃ t, (t, a + 1) ∈ A.I (j, true, 0) := by
  obtain ⟨z, α, lo, N, h1, h2, h3, h4⟩ := ring_port A h hr hv
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (h3 v (lab hv))
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (h3 u (lab hu))
  have a1 := (h4 p a).1 ⟨p, v, a, rfl, rfl, hp, hv⟩
  have a2 := (h4 q d).1 ⟨q, u, d, rfl, rfl, hq, hu⟩
  obtain ⟨_, t, e, -, e2, -, ht⟩ := (h4 (p + 1) (a + 1)).2 ⟨by omega, by omega, by omega⟩
  obtain rfl : e = a + 1 := by omega
  exact ⟨t, ht⟩

theorem zip_cont {S : List (ℕ × ℕ)} {L : List ℕ} (hS : S = L.zipIdx) {u : ℕ} (hu : (u, d) ∈ S) (had : a < d) : ∃ t, (t, a + 1) ∈ S := by
  have h1 := (List.getElem?_eq_some_iff.1 ((P1648.mem_zip hS).1 hu)).1
  exact ⟨_, (P1648.mem_zip hS).2 (List.getElem?_eq_getElem (show a + 1 < L.length by omega))⟩

/-- **The positions in a source port have no gaps.** -/
theorem cont (hN : P1629.Normal c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) {u : ℕ} (hv : (v, a) ∈ A.I s) (hu : (u, d) ∈ A.I s) (had : a < d) : ∃ t, (t, a + 1) ∈ A.I s := by
  obtain ⟨j, o, k⟩ := s
  obtain rfl : o = true := ho
  have hk : k = 0 ∨ k = 1 := (port_shape hs).2
  rcases source_cases A hs rfl hv with ⟨t, u', hj⟩ | ⟨n, r, h, -⟩ | ⟨r, hj, hr, hk1⟩
  · obtain ⟨pair, hp⟩ := cut_ex hN A.hx
    obtain ⟨-, -, g3, g4, -⟩ := P1648.central_read hj (A.valid hj) hp
    rcases hk with rfl | rfl
    · exact zip_cont g3 hu had
    · exact zip_cont g4 hu had
  · by_cases hr : r.isSweep = true
    · exact sweep_cont A h hr hk hu had
    · by_cases hr' : isRing r = true
      · rcases hk with rfl | rfl
        · exact ring_cont A h hr' hv hu had
        · obtain ⟨_, _, _, _, -, -, -, -, -, -, h7, -⟩ := P1648.face_read h.1 hr' (A.valid h.1)
          exact zip_cont h7 hu had
      · obtain ⟨b, ε, rfl⟩ := P1803.bridge_of (h.2.2.resolve_left hr) hr'
        unfold Smp.I at hv
        rw [P1647.interface_eq A.x A.P h.1] at hv; unfold MosaicPiece.outputs at hv; rw [request_eq] at hv; simp at hv
  · obtain rfl : k = 1 := hk1
    obtain ⟨_, _, _, _, -, -, -, -, -, -, h7, -⟩ := P1648.face_read hj hr (A.valid hj)
    exact zip_cont h7 hu had

/-- **Neighbours have the positions a and a+1.** -/
theorem suc_pos (hN : P1629.Normal c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (h : Suc c A.x A.P A.m s v w) :
    (s.2.2 = 0 ∧ ∃ a, (v, a) ∈ A.I s ∧ (w, a + 1) ∈ A.I s) ∨ s.2.2 = 1 ∧ ∃ a, (w, a) ∈ A.I s ∧ (v, a + 1) ∈ A.I s := by
  have key : ∀ {v w}, Nxt c A.x A.P A.m s v w → ∃ a, (v, a) ∈ A.I s ∧ (w, a + 1) ∈ A.I s := by
    rintro v w ⟨a, b, h1, h2, h3, h4⟩
    obtain ⟨t, ht⟩ := cont hN A hs ho h1 h2 h3
    have := h4 _ _ ht
    obtain rfl : b = a + 1 := by omega
    exact ⟨a, h1, h2⟩
  unfold Suc at h
  rcases (port_shape hs).2 with hk | hk
  · rw [ite_eq_left hk] at h; exact .inl ⟨hk, key h⟩
  · rw [ite_eq_right (by omega)] at h; exact .inr ⟨hk, key h⟩

end CriticalFK.P1932
