import CriticalFK.P1983Lay
import CriticalFK.P1649Slots

/-! P1983: the pieces of a map which is laid out without gaps (`Lay`) cover the sphere. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1983
open I01 S03 P873 P872 P865
open P1302 (callers childStep)
open P1598 (rq pc pc_request pc_mem mem_pc)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {y : PalmSample}

/-- What the pieces cover. -/
def Region (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (y : PalmSample) : Set (ST1.FlagSphere (ST1.representative y.2.1.1.1).1.val) :=
  {z | ∃ i r, (rq c)[i]? = some r ∧ z ∈ (pc c y P m i r).cell}

namespace Lay
variable (L : Lay c P m y)
include L

/-- Every step before the terminal lies in a sweep or is designated. -/
theorem full {a : S12.Address} : ∀ (n : ℕ) {i r}, (rq c)[i]? = some r → r.address = a → (pc c y P m i r).first = n →
    ∀ l < n, ∃ j s, (rq c)[j]? = some s ∧ s.address = a ∧ (s.isSweep = true ∨ s.isJump = true) ∧
      (pc c y P m j s).first ≤ l ∧ l < (pc c y P m j s).last := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi ha hn l hl
    obtain ⟨p, hp, h1, h2, h3⟩ := L.nogap _ (pc_mem hi) (by rw [hn]; omega)
    obtain ⟨j, s, hj, rfl, hs⟩ := mem_pc hp
    rw [hs, pc_request, ha] at h1
    rw [hs] at h2
    rw [hn] at h3
    have hlt : (pc c y P m j s).first < (pc c y P m j s).last := by
      have hv := L.valid j s hj
      rcases h2 with h2 | h2
      · cases s <;> first | exact hv.2.2.2.2.2.1 | cases h2
      · obtain ⟨d, hd⟩ := L.caller (address_mem hj)
        obtain ⟨-, -, -, -, h, -⟩ := P872.jump_read hd h2 rfl hv
        have h : (pc c y P m j s).last = (pc c y P m j s).first + 1 := h
        omega
    by_cases h6 : (pc c y P m j s).first ≤ l
    · exact ⟨j, s, hj, h1, h2, h6, by omega⟩
    · exact ih _ (by omega) hj h1 rfl l (by omega)

/-- The disk of a caller is covered, if the disks of its children are. -/
theorem cell_of {a : S12.Address} (ha : a ∈ callers c) (hk : ∀ s, child a s ∈ callers c → nameCell y (child a s) ⊆ Region c P m y) :
    nameCell y a ⊆ Region c P m y := by
  obtain ⟨d, hd⟩ := L.caller ha
  obtain ⟨j, t, hj⟩ := L.term a ha
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (L.valid j _ hj).2.2.1
  set T := (pc c y P m j (.terminal a t)).first with hT
  have hw' : mosaicState y a T = some w := hw
  have hlen : T ≤ (mosaicTrace y a).length := P1374.state_length (by rw [hw']; rfl)
  have key : ∀ (k l : ℕ), T = l + k → ∀ z, mosaicState y a l = some z → z.disk.cell ⊆ Region c P m y := by
    intro k
    induction k with
    | zero =>
      rintro l h z hz
      obtain rfl : l = T := h.symm
      cases hw'.symm.trans hz
      refine fun v hv => ⟨j, _, hj, ?_⟩
      have h6 : (pc c y P m j (.terminal a t)).cell = ((pc c y P m j (.terminal a t)).after.map (·.disk.cell)).getD ∅ := rfl
      rw [h6, hw]; exact hv
    | succ k ih =>
      intro l h z hz
      have he := List.getElem?_eq_getElem (show l < (mosaicTrace y a).length by omega)
      set e := (mosaicTrace y a)[l]
      obtain ⟨z', hz', hpe, hx, -, hn⟩ := step_data hd he
      cases hz.symm.trans hz'
      have h1 := ih (l + 1) (by omega) _ hn
      obtain ⟨i, r, hi, hr, hkind, h2, h3⟩ := L.full T hj rfl rfl l (by omega)
      subst hr
      have hc := event_cover hx hpe
      -- the disk cut off and what the step exposes
      suffices h4 : e.child.cell ⊆ Region c P m y ∧ (∀ s j, e.step = .bridge s j → activeEdgeTrace z ⊆ Region c P m y) ∧
          ∀ s runs, e.step = .face s runs → (facePanel y.2.1 z e).slice 0 runs.length ⊆ Region c P m y by
        cases hs : e.step with
        | bridge s j => rw [hs] at hc; exact hc.trans (union_subset (union_subset h4.1 (h4.2.1 s j hs)) h1)
        | face s runs => rw [hs] at hc; exact hc.2.trans (union_subset (union_subset h4.1 (h4.2.2 s runs hs)) h1)
      rcases hkind with hk' | hk'
      · obtain ⟨u, v, huv⟩ : ∃ u v, r = .sweep r.address u v := by cases r <;> first | exact ⟨_, _, rfl⟩ | cases hk'
        have hi2 := hi.trans (congrArg some huv)
        rw [huv] at h2 h3
        have hcov : e.child.cell ∪ exposedOperation y.2.1 z e ⊆ Region c P m y :=
          fun p hp => ⟨i, _, hi2, sweep_covers hd P (rq c) m i u v h2 h3 he hz hp⟩
        refine ⟨subset_union_left.trans hcov, fun s j hs => ?_, fun s runs hs => ?_⟩
        · refine subset_trans ?_ (subset_union_right.trans hcov)
          unfold exposedOperation; rw [hs]
        · rw [hs] at hc
          refine subset_trans ?_ (subset_union_right.trans hcov)
          unfold exposedOperation; rw [hs]; dsimp only; rw [hc.1]
          exact subset_union_left
      · have hv := L.valid i r hi
        obtain ⟨e', z', he', hzq, hl', -, hcell⟩ := P872.jump_read hd hk' rfl hv
        have hl' : (pc c y P m i r).last = (pc c y P m i r).first + 1 := hl'
        obtain rfl : (pc c y P m i r).first = l := by omega
        obtain rfl := Option.some.inj (he.symm.trans he')
        obtain rfl := Option.some.inj (hz.symm.trans hzq)
        refine ⟨?_, fun s j hs => ?_, fun s runs hs => ?_⟩
        · obtain ⟨s, h5, h6⟩ := L.closed i r hi hk'
          obtain ⟨_, _, e2, -, -, -, h7, h8, -, h9⟩ := L.birth h5
          rw [← h6.symm.trans h7 |> Option.some.inj] at h8
          cases he.symm.trans h8
          exact h9 ▸ hk s h5
        · rcases hcell with ⟨-, h⟩ | ⟨s', r', h, -⟩
          · exact fun p hp => ⟨i, r, hi, by erw [h]; exact hp⟩
          · cases hs.symm.trans h
        · have hR : isRing r = true := by
            rcases P1597.ring_of_jump hk' with h | ⟨b, ε, h⟩
            · exact h
            · subst h
              obtain ⟨e2, s2, j2, -, h4, -, h5⟩ := bridge_kind hv
              cases he.symm.trans h5
              cases hs.symm.trans h4
          intro p hp
          obtain ⟨f, ⟨k', -, hlt, u, hu, hfu⟩, hp⟩ := mem_iUnion₂.1 hp
          obtain ⟨i', r', hi', hR', ha', hf', o1, o2⟩ := L.ring i r hi hR e he s runs hs _ hlt
          obtain ⟨-, e3, z3, s3, runs3, -, he3, hz3, -, -, hs3, -, -, hc3⟩ := ring_read hR' (L.valid i' r' hi')
          rw [ha'] at he3 hz3
          erw [hf'] at he3 hz3
          cases he.symm.trans he3
          cases hz.symm.trans hz3
          refine ⟨i', r', hi', ?_⟩
          rcases hc3 with h | ⟨-, -, h⟩ <;> erw [h]
          · exact mem_iUnion₂.2 ⟨f, ⟨k', o1, o2, u, hu, hfu⟩, hp⟩
          · exact mem_iUnion₂.2 ⟨f, ⟨k', Nat.zero_le _, P872.panel_bound hs k', u, hu, hfu⟩, hp⟩
  have h0 := key T 0 (Nat.zero_add _).symm _ (P874.requestState_zero hd)
  have : nameCell y a = d.disk.cell := by simp [nameCell, hd]
  rw [this]; exact h0

omit L in
theorem length_bound (l : List S12.Address) : ∃ N, ∀ a ∈ l, a.length ≤ N := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons b l ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨max b.length N, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_max_left _ _
    · exact (h a ha).trans (le_max_right _ _)

theorem cell_cover {a : S12.Address} (ha : a ∈ callers c) : nameCell y a ⊆ Region c P m y := by
  obtain ⟨N, hN⟩ := length_bound (callers c)
  have key : ∀ (k : ℕ) (a : S12.Address), a ∈ callers c → N ≤ a.length + k → nameCell y a ⊆ Region c P m y := by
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
  refine eq_univ_of_univ_subset ?_
  rw [← L.root_apart.2.2]
  refine union_subset (union_subset (L.cell_cover L.nil) (L.cell_cover L.red)) fun p hp => ?_
  obtain ⟨f, ⟨k, -, hlt, u, hu, hfu⟩, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨j, t, v, hj, o1, o2⟩ := L.central _ hlt
  exact ⟨j, _, hj, mem_iUnion₂.2 ⟨f, ⟨k, o1, o2, u, hu, hfu⟩, hp⟩⟩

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
end CriticalFK.P1983
