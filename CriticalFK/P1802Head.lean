import CriticalFK.P1684Port
import CriticalFK.P1684Many
import CriticalFK.P866Affine
import CriticalFK.P866Heights

/-! P1802: one sample, no limit. A bridge reads at the position 0 only (`bridge_zero`). In all other consumed interfaces a slot at the position 0
is the first one (`zero_head`), and the first slot stands at the position 0 (`head_zero`): a step uses up the active slot (`active_out`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1802
open I01 S08 P872 P865 P1514 P1647
open P865 (pieces_get pieceAt request_eq fine_of)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {h i k v b : ℕ} {r : MosaicRequest}

theorem fresh_shape (z : PeelState (ST1.representative x.2.1.1.1)) (E : List ℕ) (k : ℕ) :
    ∃ (l : List ℕ) (p : ℕ × ℕ → Bool), ((z.freshSides E)[k]?).getD [] = l.zipIdx.filter p := by
  rcases P1647.fresh_get x k with ⟨s, hs⟩ | hs
  · exact ⟨_, _, hs z E⟩
  · exact ⟨[], fun _ => true, hs z E⟩

/-- A bridge reads at the position 0 only. -/
theorem bridge_zero {a ε} (hi : (mosaicRequests h)[i]? = some (.bridge a ε)) (hv : (v, b) ∈ chartInterface x P h m (i, false, k)) : b = 0 := by
  rw [interface_eq x P hi] at hv
  simp only [Bool.false_eq_true, ite_false] at hv
  unfold MosaicPiece.inputs at hv
  rw [request_eq] at hv
  dsimp only at hv
  split at hv
  · rw [List.getElem?_map] at hv
    rename_i z e _ _
    cases hc : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
    | none => rw [hc] at hv; exact (List.not_mem_nil hv).elim
    | some l =>
      rw [hc] at hv
      obtain ⟨a, -, h8⟩ := List.mem_map.1 (show (v, b) ∈ l.map fun a => (a.1, 0) from hv)
      exact (congrArg Prod.snd h8).symm
  · simp at hv

/-- All other consumed interfaces are numbered lists, thinned out. -/
theorem shape (hi : (mosaicRequests h)[i]? = some r) (hb : ∀ a ε, r ≠ .bridge a ε) (k : ℕ) :
    ∃ (l : List ℕ) (p : ℕ × ℕ → Bool), chartInterface x P h m (i, false, k) = l.zipIdx.filter p := by
  have nil : ∃ (l : List ℕ) (p : ℕ × ℕ → Bool), (([] : List (List (ℕ × ℕ)))[k]?).getD [] = l.zipIdx.filter p := ⟨[], fun _ => true, by simp⟩
  rw [interface_eq x P hi]
  simp only [Bool.false_eq_true, ite_false]
  unfold MosaicPiece.inputs
  rw [request_eq]
  cases r with
  | bridge a ε => exact (hb a ε rfl).elim
  | central a b => exact nil
  | fresh a => exact nil
  | sweep a t u => dsimp only; split; exacts [fresh_shape _ _ _, nil]
  | face a ε => dsimp only; split; exacts [by split_ifs; exacts [fresh_shape _ _ _, nil], nil]
  | chunk a ε t u => dsimp only; split; exacts [by split_ifs; exacts [fresh_shape _ _ _, nil], nil]
  | terminal a t =>
    dsimp only
    split
    · split_ifs
      · rcases k with - | k
        · exact ⟨_, fun _ => true, (List.filter_true _).symm⟩
        · exact ⟨[], fun _ => true, by simp⟩
      · rcases k with - | - | k
        · exact ⟨_, fun _ => true, (List.filter_true _).symm⟩
        · exact ⟨_, fun _ => true, (List.filter_true _).symm⟩
        · exact ⟨[], fun _ => true, by simp⟩
    · exact nil

theorem zip_head {l : List ℕ} {p : ℕ × ℕ → Bool} (hv : (v, 0) ∈ l.zipIdx.filter p) : ((l.zipIdx.filter p).head?).map Prod.fst = some v := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hv
  rw [List.mem_zipIdx_iff_getElem?] at h1
  cases l with
  | nil => simp at h1
  | cons a l =>
    obtain rfl : a = v := by simpa using h1
    rw [List.zipIdx_cons, List.filter_cons_of_pos h2]; rfl

/-- **The position 0 is the first place.** -/
theorem zero_head (hi : (mosaicRequests h)[i]? = some r) (hb : ∀ a ε, r ≠ .bridge a ε) (hv : (v, 0) ∈ chartInterface x P h m (i, false, k)) :
    ((chartInterface x P h m (i, false, k)).head?).map Prod.fst = some v := by
  obtain ⟨l, p, e⟩ := shape (x := x) (P := P) (m := m) hi hb k
  rw [e] at hv ⊢; exact zip_head hv

/-- The active slot has not been left out. -/
theorem side_out {z : PeelState (ST1.representative x.2.1.1.1)} {E : List ℕ} (hE : z.frame.active ∉ E)
    (h1 : ((((z.freshSides E)[k]?).getD []).head?).map Prod.fst = some v) : (v, 0) ∈ ((z.freshSides E)[k]?).getD [] := by
  rcases P1647.fresh_get x k with ⟨s, hs⟩ | hs
  · rw [hs] at h1 ⊢
    have e : sideLabels z.frame s = (z.frame.active, 0) :: (z.frame.sideList s).reverse.zipIdx 1 := by simp [sideLabels, List.zipIdx_cons]
    rw [e, List.filter_cons_of_pos (by simpa using hE)] at h1 ⊢
    obtain rfl : z.frame.active = v := by simpa using h1
    exact List.mem_cons_self
  · rw [hs] at h1; simp at h1

/-- The active slot is used up by the next step. -/
theorem active_out {n : S12.Address} {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) :
    z.frame.active ∉ e.after.disk.boundary ++ e.child.boundary := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  obtain ⟨z', hz', -, -, hx, -⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  intro h
  rcases List.mem_append.1 h with h | h <;> obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem _).1 h
  · exact hx.slot _ (.inr ⟨d, rfl⟩) hd
  · exact hx.slot _ (.inl ⟨d, rfl⟩) hd

theorem zip_first {l : List ℕ} (h : (l.zipIdx.head?).map Prod.fst = some v) : (v, 0) ∈ l.zipIdx := by
  cases l with
  | nil => simp at h
  | cons a l =>
    obtain rfl : a = v := by simpa [List.zipIdx_cons] using h
    simp [List.zipIdx_cons]

/-- **The first slot stands at the position 0.** -/
theorem head_zero (H : finiteMosaicAdmissible x P h m) (hi : (mosaicRequests h)[i]? = some r) (hb : ∀ a ε, r ≠ .bridge a ε)
    (h1 : ((chartInterface x P h m (i, false, k)).head?).map Prod.fst = some v) : (v, 0) ∈ chartInterface x P h m (i, false, k) := by
  have hv := (fine_of H).valid i r hi
  have jump : ∀ (hr : isRing r = true), (v, 0) ∈ chartInterface x P h m (i, false, k) := by
    intro hr
    have hj := (ring_jump hr).1
    obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read hi hj hv
    have e1 : (readMosaicPiece x P (mosaicRequests h) m i r).inputs = if (readMosaicPiece x P (mosaicRequests h) m i r).holdsRoot
        then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, k4, k5]; rfl)
    rw [interface_eq x P hi] at h1 ⊢
    simp only [Bool.false_eq_true, ite_false] at h1 ⊢
    rw [e1] at h1 ⊢
    split_ifs at h1 ⊢
    · exact side_out (active_out k2 k3) h1
    · simp at h1
  cases r with
  | bridge a ε => exact (hb a ε rfl).elim
  | face a ε => exact jump rfl
  | chunk a ε t u => exact jump rfl
  | central a b => rw [interface_eq x P hi] at h1; simp [MosaicPiece.inputs, request_eq] at h1
  | fresh a => rw [interface_eq x P hi] at h1; simp [MosaicPiece.inputs, request_eq] at h1
  | sweep n t u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.2.1
    have hlt : requestStep x P (mosaicRequests h) m n t < requestStep x P (mosaicRequests h) m n u := hv.2.2.2.2.2.1
    change mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z at hz
    change mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w at hw
    rw [P1684.sweep_get hi k hz hw] at h1 ⊢
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    have hlen := P1374.state_length (by rw [hw]; rfl : (mosaicState x n (requestStep x P (mosaicRequests h) m n u)).isSome)
    have he := List.getElem?_eq_getElem (hlt.trans_le hlen)
    obtain ⟨z', hz', hp, -, -, hn⟩ := step_data hc he
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    have hzv := valid_state hc (by omega) hz
    refine side_out (fun ha => ?_) h1
    have h0 : z.frame.active ∈ z.disk.boundary := (P866.slots_boundary hzv _).1 (by simp [SlotFrame.slots])
    exact active_out hz he (List.mem_append_left _ (P866.slot_between hc (Nat.le_succ _) hlt hz hn hw h0 ha))
  | terminal n t =>
    rw [interface_eq x P hi] at h1 ⊢
    simp only [Bool.false_eq_true, ite_false] at h1 ⊢
    unfold MosaicPiece.inputs at h1 ⊢
    rw [request_eq] at h1 ⊢
    dsimp only at h1 ⊢
    split at h1
    · split_ifs at h1 ⊢
      · rcases k with - | k
        · exact zip_first h1
        · simp at h1
      · rcases k with - | - | k
        · exact zip_first h1
        · exact zip_first h1
        · simp at h1
    · simp at h1

end CriticalFK.P1802
