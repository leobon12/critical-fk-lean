import CriticalFK.P1824Hit

/-! P1824: exact facts of one realized chart: flags in an owned disk lie in no other piece, a point of a block is near a cell of
one of its pieces, an uncovered flag has a corner in a sweep or a terminal outside, and bridge edges are short. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1824
open I01 S08 P1153 P1159 P1374 P1484
open ST1 (flagInclusion representative triangleCorner)

/-- The two points of the active edge are near. -/
theorem active_near {k : ℕ+} {M : ST1.Decorated k} (z : PeelState M) {f : ST1.FlagSphere M.1.val → ST1.Sphere} {η : ℝ}
    (hf : ∀ u p q, dist (f (flagInclusion _ u p)) (f (flagInclusion _ u q)) < η) {y y'} (hy : y ∈ activeEdgeTrace z)
    (hy' : y' ∈ activeEdgeTrace z) : dist (f y) (f y') < 3 * η := by
  obtain ⟨a, ha, h1⟩ := mem_iUnion₂.1 hy
  obtain ⟨a', ha', h2⟩ := mem_iUnion₂.1 hy'
  rw [← P656.sideNumber_injective (ha.trans ha'.symm)] at h2
  obtain ⟨v, hv⟩ := P660.exists_attached M (z.disk.dart a)
  obtain ⟨u, q1, rfl, r, r', hr⟩ := P660.trace_touch _ hv h1
  obtain ⟨u', q2, rfl, s, s', hs⟩ := P660.trace_touch _ hv h2
  have g1 := hf u q1 r
  have g2 := hf v r' s'
  have g3 := hf u' s q2
  rw [← hr, ← hs] at g2
  have := dist_triangle4 (f (flagInclusion _ u q1)) (f (flagInclusion _ u r)) (f (flagInclusion _ u' s)) (f (flagInclusion _ u' q2))
  linarith

theorem dart_cell {k : ℕ+} {M : ST1.Decorated k} {D : EmbeddedDisk M} (hD : P874.Good D) {t : ST1.Flag k}
    (h : .inl t ∈ range D.dart) : range (flagInclusion M.1.val t) ⊆ D.cell := fun _ hy =>
  Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, hD.flag_mem h, hy⟩))

section
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i i' : ℕ} {l : S12.Address} {d : FanCaller (representative x.2.1.1.1)}

/-- A flag in an owned disk lies in the cell of the owner. -/
theorem owns_cell (hR : c.Realized x P m) (ho : Owns c x P m i l) (hd : finiteCaller x l = some d) {t}
    (ht : range (flagInclusion (representative x.2.1.1.1).1.val t) ⊆ d.disk.cell) :
    ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧
      range (flagInclusion (representative x.2.1.1.1).1.val t) ⊆ (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).cell := by
  obtain ⟨d', h1, h2⟩ := ho
  cases h1.symm.trans hd
  obtain ⟨r, hr, hs, h3⟩ := owner_piece hd h2
  have h4 := h3 ((P872.exact_caller x l hd).good.centre_iff (P874.centre_mem ht))
  refine ⟨r, hr, ?_⟩
  have hv := hR.1.2.1 _ (List.mem_of_getElem? (piece_at (x := x) (P := P) (m := m) hr))
  obtain ⟨c', hc'⟩ := caller_of_valid hv
  cases r with
  | sweep n t' u =>
    obtain ⟨e, he, h5⟩ := h4
    have he0 := he
    obtain ⟨y, hy⟩ := List.getElem?_of_mem he
    change ((((mosaicTrace x n).drop _).take _ : List _))[y]? = some e at hy
    rw [List.getElem?_take] at hy
    split_ifs at hy with h6
    rw [List.getElem?_drop] at hy
    obtain ⟨z, hz, hv', hx, -, -⟩ := P872.step_data hc' hy
    refine (dart_cell (P872.exact_event hx hv').1.good h5).trans ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he0
    exact fun y hy => mem_iUnion.2 ⟨⟨k, hk⟩, Or.inl hy⟩
  | terminal n t' =>
    change _ ∈ ((mosaicState x n (requestStep x P _ m n t')).map fun z => range z.disk.dart).getD ∅ at h4
    change _ ⊆ ((mosaicState x n (requestStep x P _ m n t')).map
      (fun z : PeelState (representative x.2.1.1.1) => z.disk.cell)).getD ∅
    cases hz : mosaicState x n (requestStep x P (mosaicRequests c.key.requests) m n t') with
    | none => rw [hz] at h4; exact h4.elim
    | some z =>
      rw [hz] at h4
      exact dart_cell (P872.state_anti hc' (Nat.zero_le _) (P874.requestState_zero hc') hz).1.good h4
  | _ => exact hs.elim

/-- No other piece contains a flag of an owned disk. -/
theorem owns_apart (hR : c.Realized x P m) (ho : Owns c x P m i l) (hd : finiteCaller x l = some d) {t}
    (ht : range (flagInclusion (representative x.2.1.1.1).1.val t) ⊆ d.disk.cell) {r'}
    (hr' : (mosaicRequests c.key.requests)[i']? = some r') (hne : i ≠ i')
    (ht' : range (flagInclusion (representative x.2.1.1.1).1.val t) ⊆
      (readMosaicPiece x P (mosaicRequests c.key.requests) m i' r').cell) : False := by
  obtain ⟨r, hr, h1⟩ := owns_cell hR ho hd ht
  exact ((P865.adm_of hR.1).apart i r i' r' hr hr' hne).2 t ⟨h1, ht'⟩

/-- A bridge. -/
def Bridge : MosaicRequest → Prop
  | .bridge _ _ => True
  | _ => False

/-- The cell of a ring piece is a union of whole flags. -/
theorem ring_flag {r : MosaicRequest} (hs : ¬ Solid r) (hb : ¬ Bridge r) {q : MosaicRequests} {y}
    (hy : y ∈ (readMosaicPiece x P q m i r).cell) : ∃ t, y ∈ range (flagInclusion (representative x.2.1.1.1).1.val t) ∧
      range (flagInclusion (representative x.2.1.1.1).1.val t) ⊆ (readMosaicPiece x P q m i r).cell := by
  have key : ∀ (R : RingPanel (representative x.2.1.1.1)) (lo hi : ℕ), y ∈ R.slice lo hi →
      ∃ t, y ∈ range (flagInclusion (representative x.2.1.1.1).1.val t) ∧
        range (flagInclusion (representative x.2.1.1.1).1.val t) ⊆ R.slice lo hi := by
    intro R lo hi h
    obtain ⟨t, h1, h2⟩ := mem_iUnion₂.1 h
    exact ⟨t, h2, subset_biUnion_of_mem (u := fun t => range (flagInclusion (representative x.2.1.1.1).1.val t)) h1⟩
  have e := P562.readMosaicPiece_request x P q m i r
  unfold MosaicPiece.cell at hy ⊢
  rw [e] at hy ⊢
  cases r with
  | fresh a => exact hy.elim
  | sweep _ _ _ => exact (hs trivial).elim
  | terminal _ _ => exact (hs trivial).elim
  | bridge _ _ => exact (hb trivial).elim
  | _ => exact key _ _ _ hy

/-- Two points of the cell of a bridge are near. -/
theorem bridge_near {r : MosaicRequest} (hb : Bridge r) {q : MosaicRequests} {f : ST1.FlagSphere (representative x.2.1.1.1).1.val → ST1.Sphere}
    {η : ℝ} (hf : ∀ u p q, dist (f (flagInclusion _ u p)) (f (flagInclusion _ u q)) < η) {y y'}
    (hy : y ∈ (readMosaicPiece x P q m i r).cell) (hy' : y' ∈ (readMosaicPiece x P q m i r).cell) : dist (f y) (f y') < 3 * η := by
  have e := P562.readMosaicPiece_request x P q m i r
  unfold MosaicPiece.cell at hy hy'
  rw [e] at hy hy'
  cases r with
  | bridge _ _ =>
    simp only at hy hy'
    cases hz : (readMosaicPiece x P q m i (.bridge _ _)).before with
    | none => rw [hz] at hy; exact hy.elim
    | some z => rw [hz] at hy hy'; exact active_near z hf hy hy'
  | _ => exact hb.elim

/-- A point of the region of a block lies in a flag which meets the cell of one of its pieces. -/
theorem region_near {b : Fin c.blocks} {y} (hy : y ∈ blockRegion c b x P m) :
    ∃ i ∈ c.groups.getD b.val [], ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ ∃ t,
      y ∈ range (flagInclusion (representative x.2.1.1.1).1.val t) ∧ ∃ q,
        flagInclusion (representative x.2.1.1.1).1.val t q ∈ (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).cell := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy
  unfold blockPiece at hk
  cases hg : (c.groups.getD b.val [])[k]? with
  | none => rw [hg] at hk; exact hk.elim
  | some i =>
    simp only [hg, Option.bind_eq_bind, Option.bind_some] at hk
    cases hp : (finiteMosaicPieces x P c.key.requests m)[i]? with
    | none => simp [hp] at hk
    | some p =>
      obtain ⟨r, hr, rfl⟩ := piece_request hp
      rw [hp] at hk
      have h1 := (union_subset (P538.cell_subset_star _) subset_rfl) hk
      obtain ⟨t, ⟨k', hk'⟩, h2⟩ := mem_iUnion₂.1 h1
      exact ⟨i, List.mem_of_getElem? hg, r, hr, t, h2, _, hk'⟩

/-- An uncovered flag has a corner in a sweep or a terminal outside of the block. -/
theorem uncovered_corner (hC : Covers c x P m) {b : Fin c.blocks} {t}
    (ht : ¬ range (flagInclusion (representative x.2.1.1.1).1.val t) ⊆ blockRegion c b x P m) :
    ∃ i, i ∉ c.groups.getD b.val [] ∧ ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ Solid r ∧ ∃ k : Fin 3,
      flagInclusion (representative x.2.1.1.1).1.val t (triangleCorner k) ∈
        (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).cell := by
  obtain ⟨i, r, hr, hs, k, hk⟩ := hC t
  refine ⟨i, fun hi => ht fun y hy => ?_, r, hr, hs, k, hk⟩
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
  refine mem_iUnion.2 ⟨n, ?_⟩
  have e : blockPiece c b x P m n = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) := by
    unfold blockPiece
    simp only [hn, Option.bind_eq_bind, Option.bind_some]
    exact piece_at hr
  rw [e]
  exact Or.inr (mem_iUnion₂.2 ⟨t, ⟨k, hk⟩, hy⟩)

end
end CriticalFK.P1824
#print axioms CriticalFK.P1824.owns_apart
#print axioms CriticalFK.P1824.uncovered_corner
