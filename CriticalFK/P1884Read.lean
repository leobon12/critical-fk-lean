import CriticalFK.P1884Base
import CriticalFK.P1804Wrap

/-! P1884: the slots which a slice makes: places on the rim behind it (`central_slot`, `inner_slot`), and `made`: a slot of a source interface which
appears on the caller `n` during one operation belongs to a port of this operation. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P866 P1649 P872 P873 P1514 P1801
open P965 (allEnds endOf sideLen innerBefore)
open P1800 (labels labels_mem port_mem)
open P1804 (st sp st_eq sp_eq arc_entry root_caller)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

/-- `v` is the entry number `o + δ` of the list `L`, read forward or backward from the place 0; the piece ends at `h`. -/
def Spot (L : List ℕ) (rev : Bool) (o h v δ : ℕ) : Prop :=
  o + δ < h ∧ h ≤ L.length ∧ L[if rev then (L.length - (o + δ)) % L.length else o + δ]? = some v

theorem Spot.mem {L : List ℕ} {rev : Bool} {o h : ℕ} (H : Spot L rev o h v δ) : v ∈ L := List.mem_of_getElem? H.2.2

/-- **A slot of the central ring.** -/
theorem central_slot (A : Smp c) (hp : ∃ pair, embeddedCut (markedLoop A.x) = some pair) {a b : MosaicTime} (hj : (P865.reqs c)[j]? = some (.central a b)) :
    (∀ v δ, (v, δ) ∈ A.I (j, true, 0) → Spot (rim A.x []) false (st A.x A.P A.m (P865.reqs c) j) (sp A.x A.P A.m (P865.reqs c) j) v δ) ∧
    ∀ v δ, (v, δ) ∈ A.I (j, true, 1) → Spot (rim A.x [0]) true (innerBefore (centralPanel A.x) (st A.x A.P A.m (P865.reqs c) j))
      (innerBefore (centralPanel A.x) (sp A.x A.P A.m (P865.reqs c) j)) v δ := by
  obtain ⟨pair, hp⟩ := hp
  obtain ⟨g1, g2, g3, g4, -⟩ := P1648.central_read hj (A.valid hj) hp
  have e1 : st A.x A.P A.m (P865.reqs c) j = ⌊(palmBlue A.x : ℝ) * mosaicTime A.m a⌋₊ := by rw [st_eq hj]; rfl
  have e2 : sp A.x A.P A.m (P865.reqs c) j = ⌊(palmBlue A.x : ℝ) * mosaicTime A.m b⌋₊ := by rw [sp_eq hj]; rfl
  have l1 : pair.1.boundary.length = palmBlue A.x := by rw [P656.boundary_length, (P874.central_split A.x hp).2.1]
  have l2 : pair.2.boundary.length = palmRed A.x := by rw [P656.boundary_length, (P874.central_split A.x hp).2.2.1]
  rw [e1, e2, (root_caller hp).1, (root_caller hp).2]
  refine ⟨fun v δ h => ?_, fun v δ h => ?_⟩
  · unfold Smp.I at h
    rw [g3] at h
    obtain ⟨h5, h6⟩ := arc_entry h fun r _ h => by rw [l1]; exact h.trans_le g2
    exact ⟨h5, by rw [l1]; exact g2, h6⟩
  · unfold Smp.I at h
    rw [g4] at h
    have hb : innerBefore (centralPanel A.x) (palmBlue A.x) = palmRed A.x := (P1646.Gap5_of.1 A.x pair hp).2 (by omega)
    have hw : innerBefore (centralPanel A.x) ⌊(palmBlue A.x : ℝ) * mosaicTime A.m b⌋₊ ≤ palmRed A.x := hb ▸ P1648.inner_mono _ g2
    obtain ⟨h5, h6⟩ := arc_entry h fun r _ h => by rw [l2]; exact Nat.mod_lt _ (by omega)
    exact ⟨h5, by rw [l2]; exact hw, by rw [l2]; exact h6⟩

theorem take_le (runs : List ℕ) (o : ℕ) : (runs.take o).sum ≤ runs.sum := by
  conv_rhs => rw [← List.take_append_drop o runs, List.sum_append]
  omega
theorem take_mono (runs : List ℕ) {o o' : ℕ} (h : o ≤ o') : (runs.take o).sum ≤ (runs.take o').sum := by
  have := take_le (runs.take o') o
  rwa [List.take_take, min_eq_left h] at this

/-- Begin and end of the inner side of a slice, read around the disk behind the ring. -/
def lowIn (A : Smp c) (j : ℕ) (s : F14.Side) (runs : List ℕ) : ℕ :=
  if s = .left then (runs.take (st A.x A.P A.m (P865.reqs c) j)).sum else runs.sum - (runs.take (sp A.x A.P A.m (P865.reqs c) j)).sum
def topIn (A : Smp c) (j : ℕ) (s : F14.Side) (runs : List ℕ) : ℕ :=
  if s = .left then (runs.take (sp A.x A.P A.m (P865.reqs c) j)).sum else runs.sum - (runs.take (st A.x A.P A.m (P865.reqs c) j)).sum

/-- **A slot of the inner side of a slice.** -/
theorem inner_slot (A : Smp c) (hj : (P865.reqs c)[j]? = some r) (hr : isRing r = true) :
    ∃ z e s runs, mosaicState A.x r.address (A.T j) = some z ∧ (mosaicTrace A.x r.address)[A.T j]? = some e ∧ e.step = .face s runs ∧
      (∀ v ∈ e.child.boundary, v ∉ z.disk.boundary) ∧ ∀ v δ, (v, δ) ∈ A.I (j, true, 1) → Spot e.child.boundary true (lowIn A j s runs) (topIn A j s runs) v δ := by
  have hv := A.valid hj
  obtain ⟨z, e, s, runs, h1, -, h3, h4, h5, -, h7, -⟩ := P1648.face_read hj hr hv
  have hf : A.T j = requestStep A.x A.P (mosaicRequests c.key.requests) A.m r.address (.beforeJump j) := by
    have h9 : designatedStep A.x A.P (mosaicRequests c.key.requests) A.m r.address j = _ := (P865.jump_step hj (ring_jump hr).1 hv).1
    simp only [Smp.T, requestStep, h9, Option.getD_some]
  have hz := h1.1
  have he := h1.2
  rw [← hf] at hz he
  obtain ⟨c1, hc1⟩ := (P1804.alive_of he).1
  obtain ⟨z', hz', hpe, -, -, -⟩ := step_data hc1 he
  cases hz.symm.trans hz'
  obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv (by rw [← firstAt_eq hj]; exact he) h3
  have hF := ((P1645.step_lengths hz he).2 s runs h3).2.2
  have hR : e.child.boundary.length = runs.sum := by rw [P656.boundary_length, (P865.child_size he).2 s runs h3]
  have i1 : innerBefore (facePanel A.x.2.1 z e) ⌊(runs.length : ℝ) * (cuts A.m r).1⌋₊ = (runs.take (st A.x A.P A.m (P865.reqs c) j)).sum := by
    rw [P1681.inner_face h3 hF (by omega), st_eq hj]; erw [o1]
  have i2 : innerBefore (facePanel A.x.2.1 z e) ⌊(runs.length : ℝ) * (cuts A.m r).2⌋₊ = (runs.take (sp A.x A.P A.m (P865.reqs c) j)).sum := by
    rw [P1681.inner_face h3 hF h5, sp_eq hj]; erw [o2]
  refine ⟨z, e, s, runs, hz, he, h3, P961.face_child_new hpe (P799.oldBoundary_of_subset hpe.1.1 fun t ht => ht) h3, fun v δ h8 => ?_⟩
  unfold Smp.I at h8
  rw [h7, i1, i2] at h8
  have w1 := take_le runs (sp A.x A.P A.m (P865.reqs c) j)
  have w2 := take_le runs (st A.x A.P A.m (P865.reqs c) j)
  obtain ⟨h9, h10⟩ := arc_entry h8 fun o g1 g2 => by
    rw [hR]; exact Nat.mod_lt _ (by split_ifs at g2 <;> omega)
  refine ⟨h9, ?_, by rw [hR]; exact h10⟩
  rw [hR]; unfold topIn; split_ifs <;> omega

/-- **The maker.** -/
theorem made (A : Smp c) (h : Op c n i r) (hU : Bd A.x n (A.U i) v) (hT : ¬ Bd A.x n (A.T i) v) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : v ∈ A.L s) :
    r.isSweep = true ∧ s.1 = i ∨ isRing r = true ∧ s.2.2 = 0 ∧ ∃ r', (P865.reqs c)[s.1]? = some r' ∧ isRing r' = true ∧ r'.address = n ∧ A.T s.1 = A.T i := by
  obtain ⟨j, o, k⟩ := s
  obtain rfl : o = true := ho
  obtain ⟨jl, hk⟩ := port_shape hs
  obtain ⟨r', hj⟩ : ∃ r', (P865.reqs c)[j]? = some r' := ⟨_, List.getElem?_eq_getElem jl⟩
  obtain ⟨H, hlt, sT, sU⟩ := h.states A
  have off := off_new H hlt.le sT hU hT
  obtain ⟨δ, hd⟩ := unlab hv
  have hV := A.valid hj
  -- the same caller: then the same step
  have same : ∀ {n'}, Op c n' j r' → ¬ Bd A.x n' (A.T j) v → Bd A.x n' (A.U j) v → n' = n ∧ (i = j ∨ A.T i = A.T j ∧ r.isJump = true ∧ r'.isJump = true) := by
    intro n' h' k1 k2
    obtain ⟨H', hlt', ⟨z, hz⟩, sU'⟩ := h'.states A
    obtain rfl := P1793.source_same A.adm h.occ h'.occ H H' hU off hz (fun h => k1 ⟨z, hz, h⟩) k2 hlt'.le
    refine ⟨rfl, ?_⟩
    by_contra hne
    push Not at hne
    rcases P1803.moves_apart A.adm h h' hne.1 with h1 | h1 | h1
    · exact k1 (Bd.mid H h1 hlt'.le hU k2)
    · exact hT (Bd.mid H h1 hlt.le k2 hU)
    · exact hne.2 h1.1 h1.2.1 h1.2.2
  have hin := hd
  unfold Smp.I at hin
  have ring : isRing r' = true → r.isSweep = true ∧ j = i ∨ isRing r = true ∧ k = 0 ∧ ∃ r', (P865.reqs c)[j]? = some r' ∧ isRing r' = true ∧ r'.address = n ∧ A.T j = A.T i := by
    intro hr
    have hop : Op c r'.address j r' := ⟨hj, rfl, .inr (ring_jump hr).1⟩
    rcases hk with hk | hk <;> dsimp only at hk <;> subst hk
    · obtain ⟨-, z, e, s, runs, k1, k2, k3, k4, k5, k6, -⟩ := P1793.outer_dep hj hr hV hd
      have eU : A.U j = A.T j + 1 := by
        obtain ⟨_, _, _, _, _, _, _, _, h4⟩ := P1683.jump_data A.adm hj rfl (ring_jump hr).1; exact h4
      obtain ⟨hn, h5⟩ := same hop (by rintro ⟨z', h6, h7⟩; cases k1.symm.trans h6; exact k5 h7) (by rw [eU]; exact k6)
      right
      refine ⟨?_, rfl, r', hj, hr, hn, ?_⟩
      · rcases h5 with rfl | ⟨h5, h6, -⟩
        · cases hj.symm.trans h.1; exact hr
        · obtain ⟨g, -⟩ | g := P865.jump_kind A.adm h.1 h6 h.2.1 (e := e) (by rw [← hn, show firstAt A.x A.P A.m (P865.reqs c) i = A.T j from h5]; exact k2)
          · obtain ⟨_, _, g⟩ := g; rw [k4] at g; cases g
          · exact g.2.2
      · rcases h5 with rfl | h5
        · rfl
        · exact h5.1.symm
    · obtain ⟨z, e, s, runs, k1, k2, k3, k4, k5⟩ := inner_slot A hj hr
      exact (P1793.inner_no A.adm h.occ hop.occ H hU off k1 k2 (k4 _ (k5 _ _ hd).mem) (k5 _ _ hd).mem).elim
  cases hr : r' with
  | sweep a t u =>
    subst hr
    obtain ⟨H', z, w, h1, h2, -, -, h3, h4, -⟩ := P1804.sweep_slot hj hV hk hd
    have h' : Op c a j (.sweep a t u) := ⟨hj, rfl, .inl rfl⟩
    have e1 : A.T j = _ := firstAt_eq hj
    have e2 : A.U j = _ := lastAt_eq hj
    obtain ⟨-, h5 | h5⟩ := same h' (by rintro ⟨z', h6, h7⟩; rw [e1] at h6; cases h1.symm.trans h6; exact h3 h7) (by rw [e2]; exact ⟨w, h2, h4⟩)
    · subst h5
      cases hj.symm.trans h.1
      exact .inl ⟨rfl, rfl⟩
    · exact absurd h5.2.2 (by simp [MosaicRequest.isJump])
  | central a b =>
    subst hr
    have hp : ∃ pair, embeddedCut (markedLoop A.x) = some pair := by obtain ⟨d, hd⟩ := H.1; exact P865.cut_of hd
    obtain ⟨n1, n2⟩ := P1793.central_no H hU off
    obtain ⟨k1, k2⟩ := central_slot A hp hj
    rcases hk with hk | hk <;> dsimp only at hk <;> subst hk
    · exact (n1 (k1 _ _ hd).mem).elim
    · exact (n2 (k2 _ _ hd).mem).elim
  | bridge a ε => subst hr; rw [P1647.interface_eq A.x A.P hj] at hin; unfold MosaicPiece.outputs at hin; rw [request_eq] at hin; simp at hin
  | fresh a => subst hr; rw [P1647.interface_eq A.x A.P hj] at hin; unfold MosaicPiece.outputs at hin; rw [request_eq] at hin; simp at hin
  | terminal a t => subst hr; rw [P1647.interface_eq A.x A.P hj] at hin; unfold MosaicPiece.outputs at hin; rw [request_eq] at hin; simp at hin
  | face a ε => exact ring (by rw [hr]; rfl)
  | chunk a ε t u => exact ring (by rw [hr]; rfl)

end CriticalFK.P1884
