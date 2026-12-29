import CriticalFK.P1801Ends
import CriticalFK.P1800Births
import CriticalFK.P1793

/-! P1801: every interface shows every label once, in every realization of a code (`onceAll_of`, `plain_of`), and the slots at the positions 0 pass over
(`roles_of`). The only case which needs a second realization is a terminal at `.start`, whose target could be its source: then its right port has one label. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1801
open I01 S08 P866 P1649
open P965 (allEnds endOf)
open P1800 (labels allLabels rowAt row labels_mem rows_same port_mem Wide wide_out)
open P1802 (Once once_nil once_side)
open P1793 (sd)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i y v b : ℕ} {n : S12.Address}

/-- A numbered list, thinned out. -/
def Thin (S : List (ℕ × ℕ)) : Prop := ∃ (l : List ℕ) (p : ℕ × ℕ → Bool), S = l.zipIdx.filter p

theorem Thin.nil : Thin [] := ⟨[], fun _ => true, by simp⟩
theorem Thin.zip (l : List ℕ) : Thin l.zipIdx := ⟨l, fun _ => true, (List.filter_true _).symm⟩

theorem Thin.sorted {S : List (ℕ × ℕ)} (h : Thin S) : S.Pairwise fun u v => u.2 < v.2 := by
  obtain ⟨l, p, rfl⟩ := h
  refine List.Pairwise.filter _ ?_
  rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
  exact List.pairwise_lt_range'

theorem nodup_of {S : List (ℕ × ℕ)} (h : S.Pairwise fun u v => u.2 < v.2) (ho : Once S) : (S.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine h.imp_of_mem ?_
  rintro ⟨v, a⟩ ⟨w, b⟩ h1 h2 h3 (rfl : v = w)
  have := ho v a b h1 h2
  dsimp only at h3; omega

/-- The shape of a created interface. -/
theorem out_shape (i k : ℕ) : Thin (chartInterface x P c.key.requests m (i, true, k)) := by
  cases hi : (mosaicRequests c.key.requests)[i]? with
  | none =>
    have : chartInterface x P c.key.requests m (i, true, k) = [] := by simp only [chartInterface, P865.pieces_get, P865.pieceAt, hi, Option.map_none]
    rw [this]; exact .nil
  | some r =>
  rw [P1647.interface_eq x P hi]
  simp only [ite_true]
  unfold MosaicPiece.outputs
  rw [P865.request_eq]
  have nil : Thin ((([] : List (List (ℕ × ℕ)))[k]?).getD []) := by simpa using Thin.nil
  have two : ∀ {l l' : List (ℕ × ℕ)}, Thin l → Thin l' → Thin (([l, l'][k]?).getD []) := by
    intro l l' h h'
    rcases k with - | - | k
    · exact h
    · exact h'
    · simpa using Thin.nil
  cases r with
  | sweep a t u => dsimp only; split; exacts [P1802.fresh_shape _ _ _, nil]
  | central a b => exact two (.zip _) (.zip _)
  | face a ε => dsimp only; split; exacts [two ⟨_, _, rfl⟩ (.zip _), nil]
  | chunk a ε t u => dsimp only; split; exacts [two ⟨_, _, rfl⟩ (.zip _), nil]
  | _ => exact nil

/-- There are two ports on each side. -/
theorem no_third (i k : ℕ) (o : Bool) : chartInterface x P c.key.requests m (i, o, k + 2) = [] := by
  cases hi : (mosaicRequests c.key.requests)[i]? with
  | none => simp only [chartInterface, P865.pieces_get, P865.pieceAt, hi, Option.map_none]
  | some r =>
  rw [P1647.interface_eq x P hi]
  have fr : ∀ (z : PeelState (ST1.representative x.2.1.1.1)) E, ((z.freshSides E)[k + 2]?).getD [] = [] := fun z E => by simp [PeelState.freshSides]
  cases o
  · simp only [Bool.false_eq_true, ite_false]
    unfold MosaicPiece.inputs
    rw [P865.request_eq]
    cases r <;> dsimp only <;> (repeat' split) <;> first | exact fr _ _ | simp [PeelState.freshSides]
  · simp only [ite_true]
    unfold MosaicPiece.outputs
    rw [P865.request_eq]
    cases r <;> dsimp only <;> (repeat' split) <;> first | exact fr _ _ | simp

theorem other_nil {q : BoundaryPort} (hq : q ∉ prts c) : chartInterface x P c.key.requests m q = [] := by
  obtain ⟨i, o, k⟩ := q
  by_contra h
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ h
  have hi := port_lt hu
  rcases k with - | - | k
  · exact hq (port_mem hi o (.inl rfl))
  · exact hq (port_mem hi o (.inr rfl))
  · exact h (no_third i k o)

theorem port_shape {q : BoundaryPort} (hq : q ∈ prts c) : q.1 < (P865.reqs c).length ∧ (q.2.2 = 0 ∨ q.2.2 = 1) := by
  have key : ∀ {o}, q ∈ chartPorts c.key.requests o → q.1 < (P865.reqs c).length ∧ (q.2.2 = 0 ∨ q.2.2 = 1) := by
    intro o h
    obtain ⟨i, h1, h2⟩ := List.mem_flatMap.1 h
    simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at h2
    have h1 := List.mem_range.1 h1
    aesop
  rcases List.mem_append.1 hq with h | h <;> exact key h

/-! ### Consumers -/

/-- Everything but a terminal at `.start`. -/
theorem moving_once (hx : c.Realized x P m) {r} (hi : (P865.reqs c)[i]? = some r) (h0 : ∀ a, r ≠ .terminal a .start) (hy : y = 0 ∨ y = 1) :
    ((chartInterface x P c.key.requests m (i, false, y)).map Prod.fst).Nodup := by
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    have hV := (P865.fine_of hx.1).valid i _ hi
    obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hi rfl hV
    have A : Alive x a := P1793.alive_step k3
    have e1 : (readMosaicPiece x P (P865.reqs c) m i (.bridge a ε)).inputs =
        (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [P865.request_eq, k4, k5]; rfl
    have e2 : (chartInterface x P c.key.requests m (i, false, y)).map Prod.fst =
        ((sideLabels z.frame (sd y)).filter fun a => a.1 ∉ e.after.disk.boundary ++ e.child.boundary).map Prod.fst := by
      rw [P1647.interface_eq x P hi]
      simp only [Bool.false_eq_true, ite_false, e1]
      rcases hy with rfl | rfl <;> (change (List.map _ (List.filter _ _)).map Prod.fst = _; rw [List.map_map]; rfl)
    rw [e2]
    exact nodup_of (Thin.sorted ⟨_, _, rfl⟩) ((once_side (A.valid k2).2.1 _).filter _)
  · have hb : ∀ a ε, r ≠ .bridge a ε := fun a ε h => hb ⟨a, ε, h⟩
    refine nodup_of (Thin.sorted (P1802.shape hi hb y)) fun v b b' h1 h2 => ?_
    obtain ⟨H, -, -, -, h3⟩ := P1793.consumer_dep hx.1 hi hy h1 h0
    obtain ⟨-, -, -, -, h4⟩ := P1793.consumer_dep hx.1 hi hy h2 h0
    rcases h3 with ⟨-, h3⟩ | ⟨⟨a, ε, h⟩, -⟩
    · rcases h4 with ⟨-, h4⟩ | ⟨⟨a, ε, h⟩, -⟩
      · exact_mod_cast h3.uniq H h4
      · exact (hb a ε h).elim
    · exact (hb a ε h).elim

/-- A frame which starts at the place 0 and shows a label twice has an empty right side. -/
theorem twice_frame {B : List ℕ} {T : ℕ} (hB : 0 < B.length) (hn : B.Nodup) {b b' : ℕ} (hb : b < b')
    (h : (v, b) ∈ ((frameAt B 0 T).active :: (frameAt B 0 T).left.reverse ++ [(frameAt B 0 T).target]).zipIdx)
    (h' : (v, b') ∈ ((frameAt B 0 T).active :: (frameAt B 0 T).left.reverse ++ [(frameAt B 0 T).target]).zipIdx) : (frameAt B 0 T).right = [] := by
  have g1 := (P1793.frame_read (v := v) (b := b) (T := T) hB).2.1 h
  have g2 := (P1793.frame_read (v := v) (b := b') (T := T) hB).2.1 h'
  have k := (List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 h')).1
  have inj : ∀ {p q : ℕ}, B[p]? = some v → B[q]? = some v → p = q := fun {p q} a b => by
    obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 a
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 b
    exact hn.getElem_inj_iff.1 (a2.trans b2.symm)
  have e : b' = B.length := by
    rcases g2 with g2 | g2
    · rcases g1 with g1 | g1
      · have := inj g1 g2; omega
      · have := (List.getElem?_eq_some_iff.1 g2).1; omega
    · exact g2.1
  simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil] at k
  unfold frameAt at k ⊢
  dsimp only at k ⊢
  have hs' : (0 + B.length - T % B.length) % B.length < B.length := Nat.mod_lt _ hB
  generalize (0 + B.length - T % B.length) % B.length = s at k hs' ⊢
  simp only [List.length_reverse, List.length_drop, List.length_rotate] at k
  obtain rfl : s = 0 := by omega
  simp

/-- A terminal at `.start`. -/
theorem start_once (hx : c.Realized x P m) (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hy : y = 0 ∨ y = 1)
    (hw : P866.freshAt x n ≠ some true → ∃ u ∈ labels x P c.key.requests m (i, false, 1), ∃ w ∈ labels x P c.key.requests m (i, false, 1), u ≠ w) :
    ((chartInterface x P c.key.requests m (i, false, y)).map Prod.fst).Nodup := by
  have A := P865.adm_of hx.1
  obtain ⟨d, hd⟩ := P865.caller_of (A.valid i _ hi) (by rintro ⟨_, _, h⟩; cases h)
  have hz := P874.requestState_zero hd
  have hn := P1804.rim_nodup hd
  have hB : 0 < d.disk.boundary.length := by
    obtain ⟨w, hw, hp⟩ := A.alive i n .start hi
    cases hz.symm.trans hw
    rw [P656.boundary_length]; exact hp
  have e := fun y => stop_ports (x := x) (P := P) (m := m) hi y hz
  by_cases hf : d.fresh = true
  · rw [e, ite_eq_left ⟨rfl, by rw [show mosaicCaller x n = some d from hd]; simpa using hf⟩]
    rcases hy with rfl | rfl
    · change ((d.disk.boundary.zipIdx).map Prod.fst).Nodup
      rw [List.zipIdx_map_fst]; exact hn
    · simp
  have hf : d.fresh = false := by simpa using hf
  have hS := P1803.source_zero hd hf
  have hnf : ¬ (requestStep x P (mosaicRequests c.key.requests) m n .start = 0 ∧
      ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true) := fun h => by
    have := h.2
    rw [show (mosaicCaller x n) = some d from hd] at this
    simp [hf] at this
  simp only [ite_eq_right hnf] at e
  have hfr0 : (P874.start x d).frame = frameAt d.disk.boundary 0 (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)) := by
    change frameAt d.disk.boundary d.sourceIndex _ = _
    rw [hS]
  rw [hfr0] at e
  set T := d.disk.boundary.idxOf ((d.target x.2.1).getD d.active)
  rcases hy with rfl | rfl
  · rw [e]
    refine nodup_of (Thin.sorted (.zip _)) ?_
    obtain ⟨u, h1, w, h2, h3⟩ := hw (by simp [P866.freshAt, show mosaicCaller x n = some d from hd, hf])
    have hr : (frameAt d.disk.boundary 0 T).right ≠ [] := by
      intro h0
      have e1 : labels x P c.key.requests m (i, false, 1) = [(frameAt d.disk.boundary 0 T).active] := by
        unfold labels; rw [e]
        change (sideLabels (frameAt d.disk.boundary 0 T) .right).map Prod.fst = _
        simp [sideLabels, SlotFrame.sideList, h0]
      rw [e1, List.mem_singleton] at h1 h2
      exact h3 (h1.trans h2.symm)
    intro v b b' k1 k2
    rcases lt_trichotomy b b' with h | h | h
    · exact (hr (twice_frame hB hn h k1 k2)).elim
    · exact h
    · exact (hr (twice_frame hB hn h k2 k1)).elim
  · rw [e]
    change ((sideLabels (frameAt d.disk.boundary 0 T) .right).map Prod.fst).Nodup
    refine nodup_of (Thin.sorted ⟨_, fun _ => true, (List.filter_true _).symm⟩) fun v b b' k1 k2 => ?_
    have g1 := (P1793.frame_read (v := v) (b := b) (T := T) hB).2.2 k1
    have g2 := (P1793.frame_read (v := v) (b := b') (T := T) hB).2.2 k2
    have inj : ∀ {p q : ℕ}, d.disk.boundary[p]? = some v → d.disk.boundary[q]? = some v → p = q := fun {p q} a b => by
      obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 a
      obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 b
      exact hn.getElem_inj_iff.1 (a2.trans b2.symm)
    rcases g1 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;> rcases g2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · omega
    · have := inj a2 b3; omega
    · have := inj a3 b2; omega
    · have := inj a3 b3; omega

end CriticalFK.P1801
