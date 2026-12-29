import CriticalFK.P2155Lay

/-! P2155: the pieces of a map which is laid out as in `Lay` cover the sphere. Followed are the centres of the flags: a piece which contains the
centre of a flag contains the flag, and a disk without a triangle has no centre. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2155
open I01 S03 P873 P872 P865
open P1302 (callers childStep)
open P1598 (rq pc pc_request pc_mem mem_pc)
open P1983 (Region address_mem)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {y : PalmSample}

theorem slice_whole {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {lo hi : ℕ} {t : ST1.Flag n}
    (h : ST1.flagInclusion M.1.val t P874.centre ∈ r.slice lo hi) : range (ST1.flagInclusion M.1.val t) ⊆ r.slice lo hi := by
  obtain ⟨t', ht, q, hq⟩ := mem_iUnion₂.1 h
  obtain rfl := (P874.centre_flag hq.symm).2
  exact fun p hp => mem_iUnion₂.2 ⟨t', ht, hp⟩

/-- A piece with the centre of a flag contains the flag. -/
theorem whole_flag {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} (hv : (readMosaicPiece y P q m i r).Valid P q m) {t}
    (ht : centreOf y t ∈ (readMosaicPiece y P q m i r).cell) :
    range (ST1.flagInclusion (ST1.representative y.2.1.1.1).1.val t) ⊆ (readMosaicPiece y P q m i r).cell := by
  by_cases hr : IsCentral r
  · obtain ⟨u, v, rfl⟩ := hr
    exact slice_whole (r := centralPanel y) ht
  obtain ⟨d, hd⟩ := caller_of hv hr
  cases r with
  | central u v => exact (hr ⟨u, v, rfl⟩).elim
  | fresh a => exact ht.elim
  | sweep a u v =>
    obtain ⟨l, e, z, h1, h2, he, hz, hy⟩ := sweep_cell hd P q m i u v ht
    refine subset_trans ?_ (sweep_covers hd P q m i u v h1 h2 he hz)
    obtain ⟨z', -, hpe, hx, -, -⟩ := step_data hd he
    rcases hy with hy | hy
    · have G := (exact_event hx hpe).1.good
      exact (G.range_subset (G.centre_iff hy)).trans subset_union_left
    · refine subset_trans ?_ subset_union_right
      unfold exposedOperation at hy ⊢
      split at hy
      · exact (P874.edge_centre hy).elim
      · rcases hy with hy | hy
        · exact (slice_whole hy).trans subset_union_left
        · exact (P874.edge_centre hy).elim
  | terminal a u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have hz' : mosaicState y a (readMosaicPiece y P q m i (.terminal a u)).first = some z := hz
    have h6 : (readMosaicPiece y P q m i (.terminal a u)).cell = z.disk.cell := by
      have h6 : (readMosaicPiece y P q m i (.terminal a u)).cell =
        ((readMosaicPiece y P q m i (.terminal a u)).after.map (·.disk.cell)).getD ∅ := rfl
      rw [h6, hz]; rfl
    rw [h6] at ht ⊢
    have G := (state_anti hd (Nat.zero_le _) (P874.requestState_zero hd) hz').1.good
    exact G.range_subset (G.centre_iff ht)
  | _ =>
    obtain ⟨e, z, he, hz, -, -, h⟩ := jump_read hd rfl rfl hv
    rcases h with ⟨-, h⟩ | ⟨s, runs, hs, h⟩
    · rw [h] at ht; exact (P874.edge_centre ht).elim
    · rcases h with h | ⟨-, -, h⟩ <;> rw [h] at ht ⊢ <;> exact slice_whole ht

/-- What the pieces cover, and all points which are no centre. -/
def Reg (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (y : PalmSample) : Set (ST1.FlagSphere (ST1.representative y.2.1.1.1).1.val) :=
  Region c P m y ∪ {p | ∀ t, p ≠ centreOf y t}

namespace Lay
variable (L : Lay c P m y)
include L

/-- The disk of a caller is covered, if the disks of its children are. -/
theorem cell_of {a : S12.Address} (ha : a ∈ callers c) (hk : ∀ s, child a s ∈ callers c → nameCell y (child a s) ⊆ Reg c P m y) :
    nameCell y a ⊆ Reg c P m y := by
  obtain ⟨d, hd⟩ := L.caller ha
  obtain ⟨j, t, hj⟩ := L.term a ha
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (L.valid j _ hj).2.2.1
  set T := (pc c y P m j (.terminal a t)).first with hT
  have hw' : mosaicState y a T = some w := hw
  have hlen : T ≤ (mosaicTrace y a).length := P1374.state_length (by rw [hw']; rfl)
  have key : ∀ (k l : ℕ), T = l + k → ∀ z, mosaicState y a l = some z → z.disk.cell ⊆ Reg c P m y := by
    intro k
    induction k with
    | zero =>
      rintro l h z hz
      obtain rfl : l = T := h.symm
      cases hw'.symm.trans hz
      refine fun v hv => .inl ⟨j, _, hj, ?_⟩
      have h6 : (pc c y P m j (.terminal a t)).cell = ((pc c y P m j (.terminal a t)).after.map (·.disk.cell)).getD ∅ := rfl
      rw [h6, hw]; exact hv
    | succ k ih =>
      intro l h z hz
      have he := List.getElem?_eq_getElem (show l < (mosaicTrace y a).length by omega)
      set e := (mosaicTrace y a)[l]
      obtain ⟨z', hz', hpe, hx, -, hn⟩ := step_data hd he
      cases hz.symm.trans hz'
      have h1 := ih (l + 1) (by omega) _ hn
      have hc := event_cover hx hpe
      -- the disk cut off and what the step exposes
      suffices h4 : e.child.cell ⊆ Reg c P m y ∧ (∀ s j, e.step = .bridge s j → activeEdgeTrace z ⊆ Reg c P m y) ∧
          ∀ s runs, e.step = .face s runs → (facePanel y.2.1 z e).slice 0 runs.length ⊆ Reg c P m y by
        cases hs : e.step with
        | bridge s j => rw [hs] at hc; exact hc.trans (union_subset (union_subset h4.1 (h4.2.1 s j hs)) h1)
        | face s runs => rw [hs] at hc; exact hc.2.trans (union_subset (union_subset h4.1 (h4.2.2 s runs hs)) h1)
      refine ⟨?_, fun s j hs => ?_, ?_⟩
      rotate_left
      · intro p hp
        by_cases hq : ∃ t, p = centreOf y t
        · obtain ⟨t, rfl⟩ := hq
          exact (P874.edge_centre hp).elim
        · exact .inr fun t ht => hq ⟨t, ht⟩
      all_goals rcases L.rest a j t hj l (by omega) with ⟨i, u, v, hi, h2, h3⟩ | h5
      · intro s runs hs
        have hcov : e.child.cell ∪ exposedOperation y.2.1 z e ⊆ Reg c P m y :=
          fun p hp => .inl ⟨i, _, hi, sweep_covers hd P (rq c) m i u v h2 h3 he hz hp⟩
        rw [hs] at hc
        refine subset_trans ?_ (subset_union_right.trans hcov)
        unfold exposedOperation; rw [hs]; dsimp only; rw [hc.1]
        exact subset_union_left
      · intro s runs hs p hp
        obtain ⟨f, ⟨k', -, hlt, u, hu, hfu⟩, hp⟩ := mem_iUnion₂.1 hp
        obtain ⟨i', r', hi', hR', ha', hf', o1, o2⟩ := (h5 e he).2 s runs hs _ hlt
        obtain ⟨-, e3, z3, s3, runs3, -, he3, hz3, -, -, hs3, -, -, hc3⟩ := ring_read hR' (L.valid i' r' hi')
        rw [ha'] at he3 hz3
        erw [hf'] at he3 hz3
        cases he.symm.trans he3
        cases hz.symm.trans hz3
        refine .inl ⟨i', r', hi', ?_⟩
        rcases hc3 with h | ⟨-, -, h⟩ <;> erw [h]
        · exact mem_iUnion₂.2 ⟨f, ⟨k', o1, o2, u, hu, hfu⟩, hp⟩
        · exact mem_iUnion₂.2 ⟨f, ⟨k', Nat.zero_le _, P872.panel_bound hs k', u, hu, hfu⟩, hp⟩
      · exact fun p hp => .inl ⟨i, _, hi, sweep_covers hd P (rq c) m i u v h2 h3 he hz (.inl hp)⟩
      · rcases (h5 e he).1 with ⟨s, h5, h6⟩ | h6
        · obtain ⟨_, e2, h7, h8, -, h9, -⟩ := L.birth h5
          cases h6.symm.trans h7
          cases he.symm.trans h8
          exact h9 ▸ hk s h5
        · refine fun p hp => .inr fun t ht => h6 t ?_
          subst ht
          exact (exact_event hx hpe).1.good.centre_iff hp
  have h0 := key T 0 (Nat.zero_add _).symm _ (P874.requestState_zero hd)
  have : nameCell y a = d.disk.cell := by simp [nameCell, hd]
  rw [this]; exact h0

theorem cell_cover {a : S12.Address} (ha : a ∈ callers c) : nameCell y a ⊆ Reg c P m y := by
  obtain ⟨N, hN⟩ := P1983.Lay.length_bound (callers c)
  have key : ∀ (k : ℕ) (a : S12.Address), a ∈ callers c → N ≤ a.length + k → nameCell y a ⊆ Reg c P m y := by
    intro k
    induction k with
    | zero =>
      refine fun a ha h => L.cell_of ha fun s hs => ?_
      have := hN _ hs
      rw [child_length] at this
      omega
    | succ k ih => exact fun a ha h => L.cell_of ha fun s hs => ih _ hs (by rw [child_length]; omega)
  exact key N a ha (Nat.le_add_left _ _)

/-- **The pieces cover the sphere.** -/
theorem cover : Region c P m y = univ := by
  have h : Reg c P m y = univ := by
    refine eq_univ_of_univ_subset ?_
    rw [← L.root_apart.2.2]
    refine union_subset (union_subset (L.cell_cover L.nil) (L.cell_cover L.red)) fun p hp => ?_
    obtain ⟨f, ⟨k, -, hlt, u, hu, hfu⟩, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨j, t, v, hj, o1, o2⟩ := L.central _ hlt
    exact .inl ⟨j, _, hj, mem_iUnion₂.2 ⟨f, ⟨k, o1, o2, u, hu, hfu⟩, hp⟩⟩
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨t, q, rfl⟩ : ∃ t q, p = ST1.flagInclusion (ST1.representative y.2.1.1.1).1.val t q := by
    induction p using Quotient.inductionOn with
    | _ p => exact ⟨p.1, p.2, rfl⟩
  rcases h.ge (mem_univ (centreOf y t)) with ⟨i, r, hi, h1⟩ | h1
  · exact ⟨i, r, hi, whole_flag (L.valid i r hi) h1 ⟨q, rfl⟩⟩
  · exact (h1 t rfl).elim

/-- A terminal keeps a disk with a boundary. -/
theorem alive {i a t} (hi : (rq c)[i]? = some (.terminal a t)) : ∃ z, (pc c y P m i (.terminal a t)).after = some z ∧ 0 < z.disk.filling.1 := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (L.valid i _ hi).2.2.1
  refine ⟨z, hz, ?_⟩
  have hz' : mosaicState y a (pc c y P m i (.terminal a t)).first = some z := hz
  obtain ⟨d, hd, hp⟩ := L.live a (address_mem hi)
  rcases Nat.eq_zero_or_pos (mosaicTrace y a).length with h | h
  · have h0 : (pc c y P m i (.terminal a t)).first = 0 := by
      have := P1374.state_length (by rw [hz']; rfl : (mosaicState y a (pc c y P m i (.terminal a t)).first).isSome)
      omega
    rw [h0, P874.requestState_zero hd] at hz'
    cases hz'
    exact hp
  · exact P874.valid_pos (P1649.valid_state hd h hz')

end Lay
end CriticalFK.P2155
