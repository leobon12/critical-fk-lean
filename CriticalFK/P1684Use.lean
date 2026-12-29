import CriticalFK.P1684Read

/-! P1684: a consumed slot has a place in the state in front of the consuming piece, or on the rim of a fresh disk which is kept whole. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The slot `v` is seen at the step `T` of the caller `a`, with the oriented place `X`. -/
def Cons (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (v : ℕ) (X : Crd) (a : S12.Address) (T : ℕ) : Prop :=
  Here c x P m a T ∧ Busy c a ∧ ∃ z, mosaicState x a T = some z ∧ v ∈ z.disk.boundary ∧
    ((Known c x a ∧ ∃ U, Slot z v U ∧ Near c x P m 0 X U) ∨
      (T = 0 ∧ ∃ d r, mosaicCaller x a = some d ∧ d.disk.boundary[r]? = some v ∧ X = crn d.disk.boundary r))

/-- The reading of a port: an oriented list, or a slot at consumer position 0. -/
def Reads (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (F : List (ℕ × ℕ)) (k v b : ℕ) (X : Crd) : Prop :=
  (∃ A : List ℕ, F = A.zipIdx ∧ A[b]? = some v ∧ X = ori k A b v) ∨
  (b = 0 ∧ (∀ w ∈ P1630.even c x P m, w v = 0) ∧ (∀ w ∈ P1630.even c x P m, total ((F.filter fun q => q.2 ≤ 0).map Prod.fst) w = 0) ∧
    Fair c x P m (dep c) X)

section state
variable {z : PeelState (ST1.representative x.2.1.1.1)} {v b k : ℕ} {E : List ℕ}

theorem two_sides (z : PeelState (ST1.representative x.2.1.1.1)) (hk : k < 2) :
    (([sideLabels z.frame .left, sideLabels z.frame .right])[k]?).getD [] = (sideOf k z.frame).zipIdx := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl

theorem fresh_get (h : (v, b) ∈ ((z.freshSides E)[k]?).getD []) : k < 2 ∧ (sideOf k z.frame)[b]? = some v ∧ v ∉ E := by
  have hk : k < 2 := by
    by_contra hk
    have : (z.freshSides E)[k]? = none := List.getElem?_eq_none (by simp [PeelState.freshSides]; omega)
    simp [this] at h
  have e : ((z.freshSides E)[k]?).getD [] = ((sideOf k z.frame).zipIdx).filter fun a => a.1 ∉ E := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> rfl
  rw [e, List.mem_filter, mem_zip] at h
  exact ⟨hk, h.1, by simpa using h.2⟩

theorem side_mem (hz : z.Valid) (h : (sideOf k z.frame)[b]? = some v) : v ∈ z.disk.boundary := by
  have h1 := List.mem_of_getElem? h
  rw [← (mem_cyc hz)]
  unfold sideOf at h1
  unfold cyc
  split_ifs at h1 <;> simp at h1 ⊢ <;> tauto
end state

theorem piece_get {i : ℕ} {r} (hi : (reqs c)[i]? = some r) :
    (finiteMosaicPieces x P c.key.requests m)[i]? = some (readMosaicPiece x P (reqs c) m i r) := by
  rw [pieces_get, pieceAt, hi]; rfl

/-- The slots glued by a designated bridge. -/
theorem glued_place (N : Nice c x P m) {i : ℕ} {a ε} (hi : (reqs c)[i]? = some (.bridge a ε)) {z e v}
    (hz : mosaicState x a (firstAt x P m (reqs c) i) = some z) (he : (mosaicTrace x a)[firstAt x P m (reqs c) i]? = some e)
    (hb : (readMosaicPiece x P (reqs c) m i (.bridge a ε)).before = some z) (hv : (readMosaicPiece x P (reqs c) m i (.bridge a ε)).events = [e])
    (h1 : v ∈ z.disk.boundary) (h2 : v ∉ e.after.disk.boundary ++ e.child.boundary) :
    (∀ w ∈ P1630.even c x P m, w v = 0) ∧ ∃ U, Slot z v U ∧ Fair c x P m (dep c) U := by
  have H : Here c x P m a (firstAt x P m (reqs c) i) := jump_here hi rfl
  have hq : i < (reqs c).length := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨d, hd, h0⟩ := trace_pos N (here_named H)
  obtain ⟨z', hz', vz, az⟩ := here_state N H
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  rw [List.mem_append, not_or] at h2
  have wv : ∀ w ∈ P1630.even c x P m, w v = 0 := fun w hw =>
    even_glued hw hi rfl hb (hv ▸ List.mem_singleton_self _) (List.mem_append_left _ h1) h2.1 h2.2
  refine ⟨wv, ?_⟩
  obtain ⟨U, hU⟩ := slot_exists vz h1
  refine ⟨U, hU, ?_⟩
  obtain ⟨z1, hpe0, hpe, -, -, hw⟩ := step_data hd he
  obtain rfl := Option.some.inj (hz.symm.trans hpe0)
  obtain ⟨s, j, hs⟩ : ∃ s j, e.step = .bridge s j := by
    rcases jump_kind N.adm hi rfl rfl he with ⟨⟨s, j, hs⟩, -, -⟩ | ⟨-, -, h⟩
    · exact ⟨s, j, hs⟩
    · cases h
  have hj : Fair c x P m ((reqs c).length + 2) (full e.child.boundary) := by
    refine (fair_good ((jump_change N.adm hi rfl rfl).2 e he)).congr (by simp [full, P656.boundary_length]) fun w _ => rfl
  rcases (P1647.mem_boundary vz).1 h1 with rfl | rfl | ⟨s', h, h3⟩
  · obtain rfl := hU.unique vz (slot_active z); exact fair_zero
  · obtain ⟨z0, hz0, -⟩ := P1648.zero_state hd
    have : e.after.frame.target = z.frame.target := (P1647.target_state hd hz0 hw).trans (P1647.target_state hd hz0 hz).symm
    exact (h2.1 (by rw [P1647.mem_boundary hpe.2.1]; exact .inr (.inl this.symm))).elim
  · obtain ⟨-, g1, -, g2⟩ := P1647.bridge_eats hd h0 hz he hs
    obtain ⟨rfl, rfl⟩ := (g2 s' h v h3).1 (by rw [List.mem_append, not_or]; exact h2)
    rw [P799.bridgeBoundaries_of _ _ z e hpe s' j hs] at hj
    have e1 : (e.after.frame.sideList s').length + 1 + 1 = (z.frame.sideList s').length - j := by omega
    have tot : ∀ w, total (z.frame.sideList s') w = total ((z.frame.sideList s').take ((e.after.frame.sideList s').length + 1)) w + w v +
        total ((z.frame.sideList s').drop ((z.frame.sideList s').length - j)) w := fun w => by
      rw [← take_succ_total h3, e1, ← total_append, List.take_append_drop]
    have hle : (z.frame.sideList s').length - ((z.frame.sideList s').length - j) = j := by omega
    cases s' with
    | left =>
      obtain rfl := hU.unique vz (slot_left h3)
      refine ((hj.add (fair_one)).mono (by unfold dep; omega)).congr ?_ fun w hw => ?_
      · simp only [P799.bridgeList, full, List.length_reverse, List.length_drop, Prod.fst_add, hle]
        simp only [S08.SlotFrame.sideList] at g1 ⊢; omega
      · have := tot w
        simp only [S08.SlotFrame.sideList] at this
        simp only [P799.bridgeList, full, total_reverse, Prod.snd_add, Pi.add_apply, S08.SlotFrame.sideList, (az w hw).1, wv w hw]
        rw [this, wv w hw]; ring
    | right =>
      obtain rfl := hU.unique vz (slot_right h3)
      refine ((hj.add (fair_one)).neg.mono (by unfold dep; omega)).congr ?_ fun w hw => ?_
      · simp only [P799.bridgeList, full, List.length_drop, Prod.fst_add, Prod.fst_neg, Prod.fst_sub, crn_fst, hle]
        simp only [S08.SlotFrame.sideList] at g1 ⊢; omega
      · have := tot w
        simp only [S08.SlotFrame.sideList] at this
        simp only [P799.bridgeList, full, Prod.snd_add, Prod.snd_neg, Prod.snd_sub, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, S08.SlotFrame.sideList, crn_snd]
        rw [this, wv w hw]; ring

end CriticalFK.P1684
