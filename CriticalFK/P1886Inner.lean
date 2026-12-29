import CriticalFK.P1886Kinds

/-! P1886: `First` for the inner side of a slice of a ring, and for every source (`first_or`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1886
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P865 hiding reqs
open P866 (rim rimPos sgn Steady reqs)
open P1801 (Comm Ports adr mem_comm)
open P965 (arc innerBefore rimLen sideLen)
open P1804 (strictly rim_eq dart_of_rim caller_of_rim prefix_of_under rimPos_eq st sp st_eq sp_eq)

variable {c : FiniteChartCode} {s t : BoundaryPort} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address}

/-- One slot on the inner side of a slice. -/
theorem inner_slot {r} (hx : c.Realized x P m) {i v δ : ℕ} (hi : (reqs c)[i]? = some r) (hr : isRing r = true) (h8 : (v, δ) ∈ chartInterface x P c.key.requests m (i, true, 1)) :
    ∃ z e side runs, mosaicState x r.address (firstAt x P m (reqs c) i) = some z ∧ (mosaicTrace x r.address)[firstAt x P m (reqs c) i]? = some e ∧ e.step = .face side runs ∧
      v ∈ e.child.boundary ∧ v ∉ z.disk.boundary ∧ (∃ d ∈ range z.disk.dart, sideNumber d = v) ∧
      ∃ u : ℕ, ((u : ℤ) = if side = .left then ((runs.take (st x P m (reqs c) i)).sum : ℤ) else (runs.sum : ℤ) - (runs.take (sp x P m (reqs c) i)).sum) ∧
        u + δ < e.child.boundary.length ∧ e.child.boundary[(e.child.boundary.length - (u + δ)) % e.child.boundary.length]? = some v := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  have hv := A.valid _ _ hi
  have hju := (ring_jump hr).1
  obtain ⟨z, e, s, runs, h1, h2, h3, h4, h5, -, h7, -⟩ := P1648.face_read hi hr hv
  have hf : firstAt x P m (reqs c) i = requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump i) := by
    have h9 : designatedStep x P (mosaicRequests c.key.requests) m r.address i = _ := (jump_step hi hju hv).1
    simp only [requestStep, h9, Option.getD_some]
  have hz := h1.1
  have he := h1.2
  rw [← hf] at hz he
  obtain ⟨c1, hc1⟩ := (P1804.alive_of he).1
  obtain ⟨z', hz', hpe, -, -, -⟩ := step_data hc1 he
  cases hz.symm.trans hz'
  obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv (by rw [← firstAt_eq hi]; exact he) h3
  have hF := ((P1645.step_lengths hz he).2 s runs h3).2.2
  have hR : e.child.boundary.length = runs.sum := by rw [P656.boundary_length, (child_size he).2 s runs h3]
  have i1 : innerBefore (facePanel x.2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ = (runs.take (st x P m (reqs c) i)).sum := by
    rw [P1681.inner_face h3 hF (by omega), st_eq hi]; erw [o1]
  have i2 : innerBefore (facePanel x.2.1 z e) ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ = (runs.take (sp x P m (reqs c) i)).sum := by
    rw [P1681.inner_face h3 hF h5, sp_eq hi]; erw [o2]
  have hsum : ∀ o, (runs.take o).sum ≤ runs.sum := fun o => by
    conv_rhs => rw [← List.take_append_drop o runs, List.sum_append]
    omega
  rw [h7, i1, i2] at h8
  have w1 := hsum (sp x P m (reqs c) i)
  have w2 := hsum (st x P m (reqs c) i)
  obtain ⟨h9, h10⟩ := P1804.arc_entry h8 fun o g1 g2 => by
    rw [hR]; exact Nat.mod_lt _ (by split_ifs at g2 <;> omega)
  have hm : v ∈ e.child.boundary := List.mem_of_getElem? h10
  obtain ⟨d, h11, h12⟩ := P1647.slot_of hm
  obtain ⟨z2, e2, g1, -, g2, -⟩ := child_at hc1 he h11
  cases hz.symm.trans g1
  refine ⟨z, e, s, runs, hz, he, h3, hm, P961.face_child_new hpe (oldBoundary_of_subset hpe.1.1 fun t ht => ht) h3 _ hm, ⟨d, g2, h12⟩,
    if s = .left then (runs.take (st x P m (reqs c) i)).sum else runs.sum - (runs.take (sp x P m (reqs c) i)).sum, ?_, ?_, ?_⟩
  · split_ifs
    · rfl
    · rw [Nat.cast_sub w1]
  · rw [hR]
    refine h9.trans_le ?_
    split_ifs <;> omega
  · rw [hR]; exact h10

theorem first_inner (hS : Steady c) (hp : Ports s t) {r} (hi : (reqs c)[s.1]? = some r) (hr : isRing r = true) (hk : s.2.2 = 1) :
    (∃ a0 Z, First c s t a0 Z) ∨ Off c s t := by
  by_cases hex : ∃ x P m, c.Realized x P m ∧ ∃ y, y ∈ Comm c s t x P m
  swap
  · exact .inr fun x P m hx y hy => (hex ⟨x, P, m, hx, y, hy⟩).elim
  obtain ⟨x0, P0, m0, hx0, y0, hy0⟩ := hex
  have hju := (ring_jump hr).1
  have hn' : Occurs (reqs c) r.address := ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, rfl⟩; cases hr), .refl⟩
  have B := fun x P m (hx : c.Realized x P m) y (hy : y ∈ Comm c s t x P m) =>
    let ⟨_, _, _, _, _, _, _, _, h9⟩ := comm_data hp hx hy
    inner_slot hx hi hr (hk ▸ h9)
  have F : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ((¬ ∃ s, Under (child r.address s) (adr c t)) → ∀ a, a <+: adr c t → y.1.1 ∉ rim x a) ∧
      ∀ s, Under (child r.address s) (adr c t) → ∀ a, a <+: child r.address s → a ≠ child r.address s → y.1.1 ∉ rim x a := by
    intro x P m hx y hy
    obtain ⟨z, e, side, runs, h1, -, -, -, h5, ⟨d, h7, h8⟩, -⟩ := B x P m hx y hy
    obtain ⟨_, _, _, _, b1, _⟩ := comm_data hp hx hy
    exact first_child (adm_of hx.1) hn' b1 h1 h7 h8 h5
  by_cases hs : ∃ s', Under (child r.address s') (adr c t)
  swap
  · exact .inr fun x P m hx y hy => (F x P m hx y hy).1 hs
  obtain ⟨s', hs⟩ := hs
  obtain ⟨S, S', hSc, hSc', hpl⟩ := P1804.ring_place hS (mem_rings.2 ⟨r, hi, hr, rfl⟩) hx0
  obtain ⟨z0, e0, s0, runs0, -, he0, hs0, -⟩ := B x0 P0 m0 hx0 y0 hy0
  let V : Finset ℕ := if s0 = .left then S else S'
  have hV : ∀ i ∈ V, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := by
    intro i h; simp only [V] at h; split_ifs at h
    · exact hSc i h
    · exact hSc' i h
  have cut : ∀ x P m, c.Realized x P m → ∀ y ∈ Comm c s t x P m, ∃ pair, embeddedCut (markedLoop x) = some pair := fun x P m hx y hy =>
    let ⟨_, _, _, _, _, ⟨_, hd⟩, _⟩ := comm_data hp hx hy; cut_of hd
  refine .inl ⟨child r.address s', ∑ j ∈ V, innerAt x0 P0 m0 (reqs c) j = 0, prefix_of_under hs, fun x P m hx =>
    ⟨(rimLen x (child r.address s') : ℤ) - ∑ j ∈ V, innerAt x P m (reqs c) j, fun y hy => ?_⟩⟩
  obtain ⟨z, e, side, runs, h1, he, h3, h4, h5, -, u, h6, h7, h8⟩ := B x P m hx y hy
  obtain ⟨_, _, _, _, b1, b2, b3, _⟩ := comm_data hp hx hy
  obtain ⟨d, hd, hde⟩ := ring_child he h4 hs b2 b3
  have hR : Rim x (child r.address s') _ y.1.1 := ⟨d, hd, by rw [hde]; exact h8⟩
  have hl : (rimLen x (child r.address s') : ℤ) = e.child.boundary.length := by rw [← P1805.rim_length, rim_eq hd, hde]
  refine ⟨P1804.rim_mem hR, (F x P m hx y hy).2 _ hs, ?_⟩
  obtain rfl : side = s0 := by
    have := P1804.side_same hS hx hx0 hi hju he he0
    rw [h3, hs0] at this; exact this
  obtain ⟨-, p2, p3⟩ := hpl x P m hx e side runs he h3
  have hu : (u : ℤ) = ∑ j ∈ V, innerAt x P m (reqs c) j := by
    rw [h6, p2, p3]; simp only [V]; split_ifs <;> rfl
  have hz := P1804.sum_zero hx hx0 (cut _ _ _ hx _ hy) (cut _ _ _ hx0 _ hy0) hV
  rw [rimPos_eq hR, hl, turn h7, hk, hu]
  simp only [hz]; simp [sgn]

/-- Kinds of sources. -/
theorem source_kinds (hp : Ports s t) (hx : c.Realized x P m) {y} (hy : y ∈ Comm c s t x P m) :
    ∃ r, (reqs c)[s.1]? = some r ∧ ((∃ t' u', r = .central t' u') ∨ (∃ n t' u', r = .sweep n t' u') ∨ isRing r = true) := by
  obtain ⟨_, _, _, _, _, _, _, _, h1⟩ := comm_data hp hx hy
  obtain ⟨r, hi⟩ : ∃ r, (reqs c)[s.1]? = some r := ⟨_, List.getElem?_eq_getElem (P1801.port_lt h1)⟩
  have none : (readMosaicPiece x P (reqs c) m s.1 r).outputs = [] → False := fun h => by
    rw [P1648.port_read hi, ite_eq_left rfl] at h1
    erw [h] at h1
    simp at h1
  refine ⟨r, hi, ?_⟩
  cases r with
  | fresh b => exact (none (by unfold MosaicPiece.outputs; rw [request_eq])).elim
  | face b κ => exact .inr (.inr rfl)
  | bridge b ε => exact (none (by unfold MosaicPiece.outputs; rw [request_eq])).elim
  | terminal b t => exact (none (by unfold MosaicPiece.outputs; rw [request_eq])).elim
  | central t u => exact .inl ⟨t, u, rfl⟩
  | sweep n t u => exact .inr (.inl ⟨n, t, u, rfl⟩)
  | chunk n κ t u => exact .inr (.inr rfl)

/-- **Every source.** -/
theorem first_or (hS : Steady c) (hp : Ports s t) : (∃ a0 Z, First c s t a0 Z) ∨ Off c s t := by
  by_cases hex : ∃ x P m, c.Realized x P m ∧ ∃ y, y ∈ Comm c s t x P m
  swap
  · exact .inr fun x P m hx y hy => (hex ⟨x, P, m, hx, y, hy⟩).elim
  obtain ⟨x0, P0, m0, hx0, y0, hy0⟩ := hex
  obtain ⟨r, hi, ⟨t', u', rfl⟩ | ⟨n, t', u', rfl⟩ | hr⟩ := source_kinds hp hx0 hy0
  · exact first_central hS hp hi
  · exact first_made hp ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), .refl⟩ (made_sweep hp hi)
  · rcases hp.source_kind with hk | hk
    · exact first_made hp ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, rfl⟩; cases hr), .refl⟩ (made_outer hp hi hr hk)
    · exact first_inner hS hp hi hr hk

end CriticalFK.P1886
