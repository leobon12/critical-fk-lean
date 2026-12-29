import CriticalFK.P1683Good
import CriticalFK.P1683Step

/-! P1683: the slots of all slices of one ring together: the outer side gives the new slots of the survivor and the root,
the inner side gives the boundary of the disk cut off. The same for the central ring. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1683
open I01 S03 P872 P875 P865

section panel
variable {n : ℕ+} {M : ST1.Decorated n}

/-- The weight of the slots at the base number `o`. -/
def cell (r : RingPanel M) (b : Bool) (w : Weight) (o : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r.length => r.baseIndex i = o ∧ r.outerBase i = b), ((r.label i).map w).getD 0

theorem interface_total (r : RingPanel M) (lo hi : ℕ) (b : Bool) (w : Weight) :
    total ((r.interface lo hi b).map Prod.fst) w = ∑ o ∈ Finset.Ico lo hi, cell r b w o := by
  have h1 : ∀ l : List (Fin r.length), total (l.filterMap r.label) w = (l.map fun i => ((r.label i).map w).getD 0).sum := by
    intro l
    induction l with
    | nil => simp [total_nil]
    | cons a l ih =>
      cases h : r.label a with
      | none => simp [h, ih]
      | some v => simp [h, ih, total_cons]
  unfold RingPanel.interface
  rw [List.zipIdx_map_fst, h1, ← List.sum_toFinset _ ((List.nodup_finRange _).filter _)]
  let s := Finset.univ.filter fun i : Fin r.length => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = b
  have hs : ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = b).toFinset = s := by
    ext i; simp [s]
  rw [hs, ← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Ico lo hi) (g := r.baseIndex) (by
    intro i hi; have := (Finset.mem_filter.1 hi).2; exact Finset.mem_Ico.2 ⟨this.1, this.2.1⟩)]
  refine Finset.sum_congr rfl fun o ho => Finset.sum_congr ?_ fun _ _ => rfl
  have := Finset.mem_Ico.1 ho
  ext i
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, -, h⟩, h'⟩; exact ⟨h', h⟩
  · rintro ⟨rfl, h⟩; exact ⟨⟨this.1, this.2, h⟩, rfl⟩

theorem total_range (f : ℕ → ℕ) (k : ℕ) (w : Weight) : total ((List.range' 0 k).map f) w = ∑ r ∈ Finset.range k, w (f r) := by
  rw [total_apply, List.map_map, ← List.range_eq_range']
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- A list read backwards from its root. -/
theorem total_back (l : List ℕ) {k : ℕ} (hk : l.length = k) (w : Weight) :
    ∑ r ∈ Finset.range k, w (l[(k - r) % k]?.getD 0) = total l w := by
  subst hk
  have h := total_take l w l.length le_rfl
  rw [List.take_length] at h
  rw [h]
  have inv : ∀ a ∈ Finset.range l.length, (l.length - (l.length - a) % l.length) % l.length = a := by
    intro a ha
    have ha := Finset.mem_range.1 ha
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · simp
    · rw [Nat.mod_eq_of_lt (by omega : l.length - a < l.length), Nat.mod_eq_of_lt (by omega)]; omega
  have maps : ∀ a ∈ Finset.range l.length, (l.length - a) % l.length ∈ Finset.range l.length := fun a ha =>
    Finset.mem_range.2 (Nat.mod_lt _ (by have := Finset.mem_range.1 ha; omega))
  exact Finset.sum_bij' (fun r _ => (l.length - r) % l.length) (fun r _ => (l.length - r) % l.length) maps maps inv inv
    fun _ _ => rfl

theorem before_zero (r : RingPanel M) : P965.innerBefore r 0 = 0 := by rw [P1646.before_eq]; simp

variable {r : RingPanel M} {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ}

theorem outer_all (H : P1646.Ring r rev k l f g) (w : Weight) :
    ∑ o ∈ Finset.range k, cell r true w o = ∑ o ∈ Finset.range k, w (f o) := by
  rw [Finset.range_eq_Ico, ← interface_total, H.outer (Nat.zero_le _) le_rfl, ← Finset.range_eq_Ico, ← total_range]
  cases rev <;> simp

theorem inner_all (H : P1646.Ring r rev k l f g) (hk : 0 < k) (w : Weight) :
    ∑ o ∈ Finset.range k, cell r false w o = ∑ o ∈ Finset.range l, w (g o) := by
  rw [Finset.range_eq_Ico, ← interface_total, H.inner, H.before_all hk, before_zero, ← total_range]
  cases rev <;> simp
end panel

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem slots_ring {i r} (hi : q[i]? = some r) (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) {z e}
    (hz : mosaicState x r.address (firstAt x P m q i) = some z) (he : (mosaicTrace x r.address)[firstAt x P m q i]? = some e)
    (b : Bool) : (readMosaicPiece x P q m i r).before = some z ∧ (readMosaicPiece x P q m i r).events = [e] ∧
      sliceLabels (readMosaicPiece x P q m i r) b = ((facePanel x.2.1 z e).interface (readMosaicPiece x P q m i r).outerStart
        (readMosaicPiece x P q m i r).outerStop b).map Prod.fst := by
  rw [firstAt_eq hi] at hz he
  obtain ⟨z', e', h1, h2, h3, h4⟩ := jump_before hi (ring_jump hr).1 hv
  obtain rfl := Option.some.inj (hz.symm.trans h1)
  obtain rfl := Option.some.inj (he.symm.trans h2)
  refine ⟨h3, h4, ?_⟩
  have hp : (readMosaicPiece x P q m i r).panel = facePanel x.2.1 z e := by
    unfold MosaicPiece.panel
    rw [request_eq, h3, h4]
    cases r <;> simp_all [isRing]
  unfold sliceLabels
  rw [hp]

theorem slots_span {i r} (hi : q[i]? = some r) {b : Bool} {w : Weight} {R : RingPanel (ST1.representative x.2.1.1.1)}
    (h : sliceLabels (readMosaicPiece x P q m i r) b = (R.interface (readMosaicPiece x P q m i r).outerStart
        (readMosaicPiece x P q m i r).outerStop b).map Prod.fst) :
    slots x P m q i b w = ∑ o ∈ span x P m q i, cell R b w o := by
  rw [span_eq hi, ← interface_total, ← h]
  simp [slots, pieceAt, hi]

/-- All slices of one ring. -/
theorem ring_slots (A : Adm x P q m) {n : S12.Address} {i0} (h0 : i0 ∈ rings q n) {e z side runs}
    (hz : mosaicState x n (firstAt x P m q i0) = some z) (he : (mosaicTrace x n)[firstAt x P m q i0]? = some e)
    (hs : e.step = .face side runs) (b : Bool) (w : Weight) :
    ∑ i ∈ (rings q n).filter (fun i => firstAt x P m q i = firstAt x P m q i0), slots x P m q i b w =
      ∑ o ∈ Finset.range runs.length, cell (facePanel x.2.1 z e) b w o := by
  rw [← ring_sum A h0 he hs]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hi
  obtain ⟨r, hr, h1, rfl⟩ := mem_rings.mp hi
  exact slots_span hr (slots_ring hr h1 (A.valid i r hr) (hf ▸ hz) (hf ▸ he) b).2.2

/-- All slices of the central ring. -/
theorem central_slots (A : Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair) (b : Bool) (w : Weight) :
    ∑ i ∈ centrals q, slots x P m q i b w = ∑ o ∈ Finset.range (palmBlue x), cell (centralPanel x) b w o := by
  have h1 : ∀ i ∈ centrals q, slots x P m q i b w = ∑ o ∈ span x P m q i, cell (centralPanel x) b w o := by
    intro i hi
    obtain ⟨t, u, hi⟩ := mem_centrals.mp hi
    exact slots_span hi rfl
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion fun i hi j hj hij => central_disj A hi hj hij]
  refine Finset.sum_congr (Finset.ext fun o => ⟨fun h => ?_, fun h => ?_⟩) fun _ _ => rfl
  · obtain ⟨j, hj, ho⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_range.mpr (central_bound A hj ho)
  · obtain ⟨i, rfl⟩ := (central_panel hp).2.2.1 o (Finset.mem_range.mp h)
    obtain ⟨j, hj, ho⟩ := central_full A hp i
    exact Finset.mem_biUnion.mpr ⟨j, hj, ho⟩

/-- The two roots: boundaries from the slices of the central ring. -/
theorem root_slots (A : Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair) (w : Weight) :
    ∑ i ∈ centrals q, slots x P m q i true w = total pair.1.boundary w ∧
      ∑ i ∈ centrals q, slots x P m q i false w = total pair.2.boundary w := by
  have H := P1646.central_ring hp
  obtain ⟨-, h1, h2, -⟩ := P874.central_split x hp
  have l1 := P656.boundary_length pair.1
  have l2 := P656.boundary_length pair.2
  have hb : 0 < palmBlue x := by
    by_contra h0
    obtain ⟨i, hi⟩ : ∃ i, i ∈ centrals q := by
      obtain ⟨j, hj, -⟩ := central_full A hp ⟨0, (central_panel hp).1⟩
      exact ⟨j, hj⟩
    obtain ⟨t, u, hi⟩ := mem_centrals.mp hi
    have := (A.valid i _ hi).2.2.2.2.2.2.2.2.2
    omega
  rw [central_slots A hp, central_slots A hp, outer_all H, inner_all H hb]
  refine ⟨?_, total_back _ (l2.trans h2) w⟩
  rw [← total_take _ _ _ (l1.trans h1).ge, ← h1, ← l1, List.take_length]

section code
variable {c : FiniteChartCode}

/-- The inner side of a ring is the boundary of the disk cut off. -/
theorem ring_inner (A : Adm x P (reqs c) m) {n : S12.Address} {i0} (h0 : i0 ∈ rings (reqs c) n) {e z side runs}
    (hz : mosaicState x n (firstAt x P m (reqs c) i0) = some z) (he : (mosaicTrace x n)[firstAt x P m (reqs c) i0]? = some e)
    (hv : IsPeelEvent x.2.1 z e) (hs : e.step = .face side runs) (w : Weight) :
    ∑ i ∈ (rings (reqs c) n).filter (fun i => firstAt x P m (reqs c) i = firstAt x P m (reqs c) i0),
      slots x P m (reqs c) i false w = total e.child.boundary w := by
  have hF := P1172.event_face hv hs
  obtain ⟨ρ, -, H⟩ := P1646.face_ring hv.1.1 hs hF (P874.valid_pos hv.1)
  rw [ring_slots A h0 hz he hs, inner_all H hF.1]
  exact total_back _ ((P656.boundary_length _).trans hF.2.1.symm) w

/-- The outer side of a ring: the new slots of the survivor; the root counts nothing for an even weight. -/
theorem ring_outer (A : Adm x P (reqs c) m) {n : S12.Address} {i0} (h0 : i0 ∈ rings (reqs c) n) {e z side runs}
    (hz : mosaicState x n (firstAt x P m (reqs c) i0) = some z) (he : (mosaicTrace x n)[firstAt x P m (reqs c) i0]? = some e)
    (hv : IsPeelEvent x.2.1 z e) (hs : e.step = .face side runs) {w : Weight} (hw : w ∈ P1630.even c x P m) :
    ∑ i ∈ (rings (reqs c) n).filter (fun i => firstAt x P m (reqs c) i = firstAt x P m (reqs c) i0),
      slots x P m (reqs c) i true w = ∑ i ∈ Finset.range (runs.length - 1), w (e.after.disk.boundary[i]?.getD 0) := by
  have hF := P1172.event_face hv hs
  obtain ⟨ρ, hρ, H⟩ := P1646.face_ring hv.1.1 hs hF (P874.valid_pos hv.1)
  have hpos := hF.1
  rw [ring_slots A h0 hz he hs, outer_all H]
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hN, Finset.sum_range_succ', Nat.succ_sub_one]
  suffices h : w ρ = 0 by simp [h]
  obtain ⟨R, S, hR, -, -, -, hb, hl, -⟩ := H.ex
  obtain ⟨j, hj, hj0⟩ := hR.surj 0 hpos
  have hlab := hl j hj
  rw [hj0] at hlab
  obtain ⟨i, r, hi, h1, rfl, h3, h4, h5⟩ := ring_full A h0 he hs (hb j hpos)
  obtain ⟨g1, g2, g3⟩ := slots_ring hi h1 (A.valid i r hi) (h3 ▸ hz) (h3 ▸ he) true
  have hmem : ρ ∈ sliceLabels (readMosaicPiece x P (reqs c) m i r) true := by
    rw [g3]
    unfold RingPanel.interface
    rw [List.zipIdx_map_fst]
    exact List.mem_filterMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true ⟨h4, h5, hj⟩⟩, by simpa using hlab⟩
  refine even_glued hw hi (ring_jump h1).1 g1 (g2 ▸ List.mem_singleton_self _) (List.mem_append_right _ hmem) hρ ?_
  rw [g3] at hmem
  exact outer_off hv.1.1 hmem

end code
end CriticalFK.P1683
