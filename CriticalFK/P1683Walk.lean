import CriticalFK.P1683Slices
import CriticalFK.P865Births
import CriticalFK.P1514Defs

/-! P1683: size and rim of the disk of one caller along its pieces. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1683
open I01 S03 P872 P873 P875 P865 P1514

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def siz (x : PalmSample) (n : S12.Address) (l : ℕ) : ℤ := ((mosaicState x n l).map fun z => (z.disk.filling.1 : ℤ)).getD 0
def rim (x : PalmSample) (n : S12.Address) (l : ℕ) (w : Weight) : ℤ := ((mosaicState x n l).map fun z => total z.disk.boundary w).getD 0

theorem siz_eq {n l z} (h : mosaicState x n l = some z) : siz x n l = z.disk.filling.1 := by simp [siz, h]
theorem rim_eq {n l z} (h : mosaicState x n l = some z) (w : Weight) : rim x n l w = total z.disk.boundary w := by simp [rim, h]

theorem state_valid {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l z} (hz : mosaicState x n l = some z)
    (h : 0 < l ∨ l < (mosaicTrace x n).length) : z.Valid := by
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · have hl := h.resolve_left (lt_irrefl _)
    obtain ⟨z', hz', hv, -⟩ := step_data hc (List.getElem?_eq_getElem hl)
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    exact hv.1
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hz' := hz
    rw [P874.requestState_eq hc] at hz'
    simp only [P874.stateAt, Nat.succ_eq_add_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hz'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hz'
    exact (step_data hc he).choose_spec.2.1.2.1

/-- The piece number `i` works on the disk of `n`: a sweep or a designated jump. -/
def Moves (q : MosaicRequests) (n : S12.Address) (i : ℕ) (r : MosaicRequest) : Prop :=
  q[i]? = some r ∧ r.address = n ∧ (r.isSweep = true ∨ r.isJump = true)

section code
variable {c : FiniteChartCode}

theorem sweep_change (A : Adm x P (reqs c) m) {i n t u} (hi : (reqs c)[i]? = some (.sweep n t u)) :
    Good c x P m 1 (siz x n (lastAt x P m (reqs c) i) - siz x n (firstAt x P m (reqs c) i))
      fun w => rim x n (lastAt x P m (reqs c) i) w - rim x n (firstAt x P m (reqs c) i) w := by
  have hv := A.valid i _ hi
  obtain ⟨d, hd⟩ := caller_of hv (by rintro ⟨_, _, h⟩; cases h)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
  obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have s1 : mosaicState x n (firstAt x P m (reqs c) i) = some z := by rw [firstAt_eq hi]; exact hz
  have s2 : mosaicState x n (lastAt x P m (reqs c) i) = some z' := by rw [lastAt_eq hi]; exact hz'
  have hlt : firstAt x P m (reqs c) i < lastAt x P m (reqs c) i := by rw [firstAt_eq hi, lastAt_eq hi]; exact hv.2.2.2.2.2.1
  have hlen : firstAt x P m (reqs c) i < (mosaicTrace x n).length := by
    have h3 : (((mosaicTrace x n).drop (readMosaicPiece x P (reqs c) m i (.sweep n t u)).first).take
      ((readMosaicPiece x P (reqs c) m i (.sweep n t u)).last - (readMosaicPiece x P (reqs c) m i (.sweep n t u)).first)).length =
      (readMosaicPiece x P (reqs c) m i (.sweep n t u)).last - (readMosaicPiece x P (reqs c) m i (.sweep n t u)).first := hv.2.2.2.2.2.2
    rw [List.length_take, List.length_drop] at h3
    rw [firstAt_eq hi, lastAt_eq hi] at hlt
    rw [firstAt_eq hi]
    omega
  have v1 := state_valid hd s1 (.inr hlen)
  have v2 := state_valid hd s2 (.inl (by omega))
  refine (good_sweep hi rfl).congr ?_ fun w hw => ?_
  · rw [siz_eq s1, siz_eq s2, P656.valid_perimeter v1, P656.valid_perimeter v2]
    simp only [MosaicPiece.sideChange, hz, hz', Option.map_some, Option.getD_some, S08.SideLengths.perimeter]
    push_cast; ring
  · obtain ⟨a1, a2⟩ := even_piece hw hi (.inl hz)
    obtain ⟨b1, b2⟩ := even_piece hw hi (.inr hz')
    rw [rim_eq s1, rim_eq s2, frame_total v1, frame_total v2, a1, a2, b1, b2]
    simp only [sideCount, sweep_value hi rfl, hz, hz', Option.map_some, Option.getD_some, LinearMap.sub_apply]
    ring

theorem jump_data (A : Adm x P (reqs c) m) {i n r} (hi : (reqs c)[i]? = some r) (hn : r.address = n) (hr : r.isJump = true) :
    ∃ d z e, mosaicCaller x n = some d ∧ mosaicState x n (firstAt x P m (reqs c) i) = some z ∧
      (mosaicTrace x n)[firstAt x P m (reqs c) i]? = some e ∧ (readMosaicPiece x P (reqs c) m i r).before = some z ∧
      (readMosaicPiece x P (reqs c) m i r).events = [e] ∧ lastAt x P m (reqs c) i = firstAt x P m (reqs c) i + 1 := by
  subst hn
  have hv := A.valid i _ hi
  obtain ⟨d, hd⟩ := caller_of hv (by rintro ⟨_, _, rfl⟩; cases hr)
  obtain ⟨z, e, h1, h2, h3, h4⟩ := jump_before hi hr hv
  obtain ⟨-, -, -, -, h5, -⟩ := jump_read hd hr rfl hv
  exact ⟨d, z, e, hd, by rw [firstAt_eq hi]; exact h1, by rw [firstAt_eq hi]; exact h2, h3, h4,
    by rw [firstAt_eq hi, lastAt_eq hi]; exact h5⟩

/-- Sums over slices are sums of good pairs. -/
theorem good_slices {s : Finset ℕ} (hs : ∀ i ∈ s, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) :
    Good c x P m ((reqs c).length + 1) (∑ i ∈ s, outerAt x P m (reqs c) i) (fun w => ∑ i ∈ s, slots x P m (reqs c) i true w) ∧
    Good c x P m ((reqs c).length + 1) (∑ i ∈ s, innerAt x P m (reqs c) i) (fun w => ∑ i ∈ s, slots x P m (reqs c) i false w) := by
  have hcard : s.card ≤ (reqs c).length := by
    refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_range _).le
    obtain ⟨r, hr, -⟩ := hs i hi
    exact Finset.mem_range.2 (List.getElem?_eq_some_iff.mp hr).1
  constructor
  · refine (Good.sum fun i hi => ?_).mono (show 0 + s.card ≤ _ by omega)
    obtain ⟨r, h1, h2⟩ := hs i hi
    exact good_outer h1 h2
  · refine (Good.sum fun i hi => ?_).mono (show 1 + s.card ≤ _ by omega)
    obtain ⟨r, h1, h2⟩ := hs i hi
    exact good_inner h1 h2

theorem slice_chunk {n i} (h : i ∈ rings (reqs c) n) : ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := by
  obtain ⟨r, hr, h1, -⟩ := mem_rings.1 h
  exact ⟨r, hr, by cases r <;> simp_all [isRing, MosaicRequest.isChunk]⟩

/-- A designated jump: the change of the disk, and the disk cut off. -/
theorem jump_change (A : Adm x P (reqs c) m) {i n r} (hi : (reqs c)[i]? = some r) (hn : r.address = n) (hr : r.isJump = true) :
    Good c x P m ((reqs c).length + 2) (siz x n (firstAt x P m (reqs c) i + 1) - siz x n (firstAt x P m (reqs c) i))
      (fun w => rim x n (firstAt x P m (reqs c) i + 1) w - rim x n (firstAt x P m (reqs c) i) w) ∧
    ∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x n)[firstAt x P m (reqs c) i]? = some e →
      Good c x P m ((reqs c).length + 2) e.child.filling.1 fun w => total e.child.boundary w := by
  obtain ⟨d, z, e, hd, hz, he, hb, hev, -⟩ := jump_data A hi hn hr
  obtain ⟨z', hz', hpe, hx, hS, hz1⟩ := step_data hd he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have act {w} (hw : w ∈ P1630.even c x P m) : w z.frame.active = 0 := (even_piece hw hi (.inl hb)).1
  have uniq : ∀ {e' : PeelEvent (ST1.representative x.2.1.1.1)}, (mosaicTrace x n)[firstAt x P m (reqs c) i]? = some e' → e' = e :=
    fun h => Option.some.inj (h.symm.trans he)
  have p0 := P656.valid_perimeter hpe.1
  have p1 := P656.valid_perimeter hpe.2.1
  rw [siz_eq hz, siz_eq hz1]
  rcases jump_kind A hi hr hn he with ⟨⟨s, j, hs⟩, hk, -⟩ | ⟨⟨s, runs, hs⟩, -, hk⟩
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by cases r <;> simp_all [isBridge]
    obtain ⟨g, g1, g2, g3, g4⟩ := bridge_total hpe hs
    have hg {w} (hw : w ∈ P1630.even c x P m) : w g = 0 :=
      even_glued hw hi hr hb (hev ▸ List.mem_singleton_self _) (List.mem_append_left _ g1) g2 g3
    have B := good_bridge hi hev hs
    have hj : (e.child.filling.1 : ℤ) = j := by
      have hm := hpe.2.2.2.2
      rw [hs] at hm
      cases h : e.instruction with
      | face => rw [h] at hm; exact hm.elim
      | bridge => rw [h] at hm; exact_mod_cast hm.2.2.1.symm
    have hl : (e.after.disk.filling.1 : ℤ) = z.disk.filling.1 - j - 2 := by
      have hl := hpe.2.2.2.1
      rw [hs] at hl
      rw [p0, p1]
      simp only [S08.SideLengths.perimeter]
      cases s <;> simp only [S08.lengthStep, S08.SideLengths.get, S08.SideLengths.set] at hl <;>
        obtain ⟨hh, hl⟩ := Option.ite_none_right_eq_some.mp hl <;>
        rw [← Option.some.inj hl] <;> dsimp only <;> omega
    refine ⟨((B.neg.add (good_two 1)).mono (by omega)).congr (by rw [hl]; ring) fun w hw => ?_, fun e' he' => ?_⟩
    · rw [rim_eq hz, rim_eq hz1, g4 w, hg hw, act hw]; ring
    · rw [uniq he']; exact (B.mono (by omega)).congr hj fun w _ => rfl
  · have h0 : i ∈ rings (reqs c) n := mem_rings.2 ⟨r, hi, hk, hn⟩
    obtain ⟨L1, L2⟩ := ring_lengths A h0 he hs
    obtain ⟨G1, G2⟩ := good_slices (x := x) (P := P) (m := m)
      (s := (rings (reqs c) n).filter (fun j => firstAt x P m (reqs c) j = firstAt x P m (reqs c) i))
      fun j hj => slice_chunk (Finset.mem_filter.1 hj).1
    have hF := P1172.event_face hpe hs
    refine ⟨(G1.add (good_two _)).congr ?_ fun w hw => ?_, fun e' he' => ?_⟩
    · rw [L1]; have := hF.2.2.1; omega
    · rw [rim_eq hz, rim_eq hz1, ring_outer A h0 hz he hpe hs hw]
      have := face_total hpe hx hS hs w
      rw [act hw] at this
      linarith
    · rw [uniq he']
      refine (G2.mono (by omega)).congr (by rw [L2, hF.2.1]) fun w _ => (ring_inner A h0 hz he hpe hs w).symm

/-- Two pieces of one caller. -/
theorem moves_apart (A : Adm x P (reqs c) m) {n i r j s} (h : Moves (reqs c) n i r) (h' : Moves (reqs c) n j s) (hij : i ≠ j) :
    lastAt x P m (reqs c) i ≤ firstAt x P m (reqs c) j ∨ lastAt x P m (reqs c) j ≤ firstAt x P m (reqs c) i ∨
      firstAt x P m (reqs c) i = firstAt x P m (reqs c) j := by
  obtain ⟨hi, ha, hk⟩ := h
  obtain ⟨hj, ha', hk'⟩ := h'
  have hs := A.separate i r j s hi hj hij
  rw [firstAt_eq hi, firstAt_eq hj, lastAt_eq hi, lastAt_eq hj]
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  cases r <;> cases s <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address] <;> tauto

theorem moves_lt (A : Adm x P (reqs c) m) {n i r} (h : Moves (reqs c) n i r) :
    firstAt x P m (reqs c) i < lastAt x P m (reqs c) i := by
  obtain ⟨hi, ha, hk | hk⟩ := h
  · cases r <;> simp [MosaicRequest.isSweep] at hk
    rw [firstAt_eq hi, lastAt_eq hi]; exact (A.valid i _ hi).2.2.2.2.2.1
  · obtain ⟨-, -, -, -, -, -, -, -, h⟩ := jump_data A hi ha hk
    omega

theorem move_change (A : Adm x P (reqs c) m) {n i r} (h : Moves (reqs c) n i r) :
    Good c x P m ((reqs c).length + 2) (siz x n (lastAt x P m (reqs c) i) - siz x n (firstAt x P m (reqs c) i))
      fun w => rim x n (lastAt x P m (reqs c) i) w - rim x n (firstAt x P m (reqs c) i) w := by
  obtain ⟨hi, ha, hk | hk⟩ := h
  · cases r <;> simp [MosaicRequest.isSweep] at hk
    subst ha
    exact (sweep_change A hi).mono (by omega)
  · obtain ⟨-, -, -, -, -, -, -, -, h⟩ := jump_data A hi ha hk
    rw [h]
    exact (jump_change A hi ha hk).1

/-- **Along the pieces.** If the pieces of `n` leave no step before `T` out, size and rim before step `T` are good. -/
theorem walk (A : Adm x P (reqs c) m) {n : S12.Address} {T M : ℕ} (hM : (reqs c).length + 2 ≤ M)
    (h0 : Good c x P m M (siz x n 0) (rim x n 0))
    (hcov : ∀ l < T, ∃ i r, Moves (reqs c) n i r ∧ firstAt x P m (reqs c) i ≤ l ∧ l < lastAt x P m (reqs c) i)
    (hend : ∀ i r, Moves (reqs c) n i r → firstAt x P m (reqs c) i < T → lastAt x P m (reqs c) i ≤ T) :
    Good c x P m (M + (reqs c).length) (siz x n T) (rim x n T) := by
  let R : ℕ → Finset ℕ := fun l => (Finset.range (reqs c).length).filter fun i =>
    (∃ r, Moves (reqs c) n i r) ∧ lastAt x P m (reqs c) i ≤ l
  have key : ∀ l ≤ T, (∀ i r, Moves (reqs c) n i r → firstAt x P m (reqs c) i < l → lastAt x P m (reqs c) i ≤ l) →
      Good c x P m (M + (R l).card) (siz x n l) (rim x n l) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl hend
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · exact h0.mono (Nat.le_add_right _ _)
      obtain ⟨i, r, hi, h1, h2⟩ := hcov (l - 1) (by omega)
      have hlast : lastAt x P m (reqs c) i = l := le_antisymm (hend i r hi (by omega)) (by omega)
      have hlt := moves_lt A hi
      have G := ih (firstAt x P m (reqs c) i) (by omega) (by omega) fun j s hj hjl => by
        have hne : i ≠ j := by rintro rfl; omega
        rcases moves_apart A hi hj hne with h | h | h <;> omega
      have hsub : R (firstAt x P m (reqs c) i) ⊂ R l := by
        refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, ?_, fun h => ?_⟩
        · obtain ⟨a, b, d⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨a, b, by omega⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.mp hi.1).1, ⟨r, hi⟩, hlast.le⟩
        · have := (Finset.mem_filter.1 h).2.2; omega
      have hcard := Finset.card_lt_card hsub
      have D := (move_change A hi).mono (show _ ≤ M + (R (firstAt x P m (reqs c) i)).card by omega)
      rw [hlast] at D
      exact ((G.add D).mono (by omega)).congr (by ring) fun w _ => by ring
  refine (key T le_rfl hend).mono (Nat.add_le_add_left ?_ _)
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

end code
end CriticalFK.P1683
