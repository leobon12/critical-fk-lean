import CriticalFK.P1647Slots
import CriticalFK.P1350
import CriticalFK.P1645Defs

/-! P1647: places on the unrolled rim of a caller, the rim of a bridge child, and the slots which one step consumes. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1647
open I01 S08 S03 P799 P961 P965 P872

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem mosaic_valid (h : mosaicCaller x n = some c) : P656.CallerValid c := by
  have key : ∀ (a : List ℕ) {d e : FanCaller (ST1.representative x.2.1.1.1)}, P656.CallerValid d →
      descendMosaicCaller x d a = some e → P656.CallerValid e := by
    intro a
    induction a with
    | nil => intro d e hd he; cases he; exact hd
    | cons i a ih =>
      intro d e hd he
      unfold descendMosaicCaller at he
      obtain ⟨⟨f, q, r⟩, -, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split_ifs at he
      obtain ⟨j, -, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨e', he', he⟩ := Option.bind_eq_some_iff.mp he
      exact ih (P656.detached_valid (List.mem_of_getElem? he')) he
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  have hi := P505.embeddedCut_injective _ hp
  rcases n with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact P656.fresh_valid _ hi.1 _
  · exact key a (P656.fresh_valid _ hi.2 _) h
  · exact key (i :: a) (P656.fresh_valid _ hi.1 _) h

/-- Place on the unrolled rim of the entry of height `h` on the side `s`, if the target has the place `T`. -/
def pos (T : ℤ) : F14.Side → ℤ → ℤ
  | .left, h => T - 1 - h
  | .right, h => T + 1 + h

/-- What is used of the rim and of the first frame. -/
structure Rim (x : PalmSample) (n : S12.Address) (B : List ℕ) (z : PeelState (ST1.representative x.2.1.1.1)) : Prop where
  bd : z.disk.boundary = B
  state : mosaicState x n 0 = some z
  nodup : B.Nodup
  len : (B.length : ℤ) = rimLen x n
  source : 0 ≤ sourceAt x n ∧ sourceAt x n < rimLen x n ∧ B[(sourceAt x n).toNat]? = some z.frame.active
  target : 0 ≤ targetAt x n ∧ targetAt x n < rimLen x n ∧ B[(targetAt x n).toNat]? = some z.frame.target
  per : rimLen x n = sideLen x n 0 .left + sideLen x n 0 .right + 2
  tgt : targetAt x n = sourceAt x n + sideLen x n 0 .left + 1 ∨ targetAt x n = sourceAt x n + sideLen x n 0 .left + 1 - rimLen x n
  side : ∀ (s : F14.Side) (h v : ℕ), (z.frame.sideList s)[h]? = some v →
    ∃ p : ℕ, B[p]? = some v ∧ ((p : ℤ) = pos (targetAt x n) s h ∨ (p : ℤ) = pos (targetAt x n) s h + rimLen x n ∨
      (p : ℤ) = pos (targetAt x n) s h - rimLen x n)

theorem rim_of (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) :
    ∃ z, Rim x n c.disk.boundary z ∧ z.disk = c.disk := by
  have hv := mosaic_valid hc
  obtain ⟨t, ht⟩ : ∃ t, c.target x.2.1 = some t := by
    cases h : c.target x.2.1 with
    | some t => exact ⟨t, rfl⟩
    | none => simp [mosaicTrace, hc, callerTrace, h] at h0
  have hp := P656.target_perimeter hv (by simp [ht])
  have hS : c.sourceIndex < c.disk.boundary.length := by
    rw [P656.boundary_length]; exact hv.2.2.resolve_right (by omega)
  obtain ⟨h1, h2⟩ := P656.target_spec ht
  have hnd := P656.boundary_nodup c.disk hv.1
  have hT : c.disk.boundary.idxOf t < c.disk.boundary.length := List.idxOf_lt_length_iff.2 (hv.2.1 t h1)
  have hne : c.disk.boundary.idxOf t ≠ c.sourceIndex := fun h => h2 (by
    have h3 := List.getElem?_idxOf (hv.2.1 t h1)
    unfold FanCaller.active
    rw [← h, h3]; rfl)
  have e1 : targetAt x n = c.disk.boundary.idxOf t := by simp [targetAt, hc, ht]
  have e2 : sourceAt x n = c.sourceIndex := by simp [sourceAt, hc]
  have e3 : rimLen x n = c.disk.boundary.length := by simp [rimLen, hc]
  have hst : mosaicState x n 0 = some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
    simp [mosaicState, hc, ht]
  have hs : ∀ s, sideLen x n 0 s = ((frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).sideList s).length :=
    fun s => by rw [sideLen, hst]; rfl
  have hg := P1350.gap_mod (p := c.disk.boundary.length) (s := c.sourceIndex) (by omega) hT
  have hl : (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).left.length + 1 +
      (c.sourceIndex + c.disk.boundary.length - c.disk.boundary.idxOf t) % c.disk.boundary.length = c.disk.boundary.length ∧
      (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)).right.length + 1 =
        (c.sourceIndex + c.disk.boundary.length - c.disk.boundary.idxOf t) % c.disk.boundary.length := by
    simp only [frameAt, List.length_reverse, List.length_drop, List.length_take, List.length_rotate, Nat.mod_eq_of_lt hT]
    rw [hg]; split_ifs <;> omega
  have key : ∀ s : ℕ, s < c.disk.boundary.length → (c.disk.boundary.rotate (c.disk.boundary.idxOf t))[s]? =
      c.disk.boundary[(c.disk.boundary.idxOf t + s) % c.disk.boundary.length]? := fun s hs => by
    rw [List.getElem?_rotate hs, add_comm]
  refine ⟨_, ⟨rfl, hst, hnd, e3.symm, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [e2, e3]
    refine ⟨by omega, by omega, ?_⟩
    simp only [frameAt, Nat.mod_eq_of_lt hT, Int.toNat_natCast]
    rw [key _ (Nat.mod_lt _ (by omega)), Nat.add_mod_mod, show c.disk.boundary.idxOf t + (c.sourceIndex + c.disk.boundary.length - c.disk.boundary.idxOf t) =
      c.sourceIndex + c.disk.boundary.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hS, List.getElem?_eq_getElem hS]
    rfl
  · rw [e1, e3]
    refine ⟨by omega, by omega, ?_⟩
    simp only [frameAt, Nat.mod_eq_of_lt hT, Int.toNat_natCast]
    rw [key 0 (by omega), add_zero, Nat.mod_eq_of_lt hT, List.getElem?_eq_getElem hT]
    rfl
  · rw [e3, hs, hs]; simp only [SlotFrame.sideList]; omega
  · rw [e1, e2, e3, hs]; simp only [SlotFrame.sideList]
    rw [hg] at hl; split_ifs at hl <;> omega
  · intro s h v hh
    have hlt := (List.getElem?_eq_some_iff.1 hh).1
    dsimp only at hh hlt
    cases s with
    | left =>
      rw [first_left hT hlt] at hh
      refine ⟨_, hh, ?_⟩
      have h4 := hl.1
      simp only [SlotFrame.sideList] at hlt
      rw [e1, e3]; simp only [pos]
      rcases Nat.lt_or_ge (c.disk.boundary.idxOf t + c.disk.boundary.length - 1 - h) c.disk.boundary.length with h5 | h5
      · rw [Nat.mod_eq_of_lt h5]; omega
      · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega)]; omega
    | right =>
      rw [first_right hT hlt] at hh
      refine ⟨_, hh, ?_⟩
      have h4 := hl.2
      have h6 := hl.1
      simp only [SlotFrame.sideList] at hlt
      rw [e1, e3]; simp only [pos]
      rcases Nat.lt_or_ge (c.disk.boundary.idxOf t + 1 + h) c.disk.boundary.length with h5 | h5
      · rw [Nat.mod_eq_of_lt h5]; omega
      · rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega)]; omega

/-- **The rim of a bridge child** is the top of a side, translated along the unrolled rim of the parent. -/
theorem child_rim {k : ℕ} {y : FiniteSample k} {z e} (he : IsPeelEvent y z e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j)
    {p v : ℕ} (hp : e.child.boundary[p]? = some v) (T : ℤ) : ∃ h : ℕ, (z.frame.sideList s)[h]? = some v ∧
      (z.frame.sideList s).length ≤ h + j ∧
      (p : ℤ) = pos T s h + (match s with | .left => (z.frame.sideList .left).length - T | .right => - T - 1 - ((z.frame.sideList .right).length - j)) := by
  rw [bridgeBoundaries_of k y z e he s j hs] at hp
  have hj : j + 2 ≤ (z.frame.sideList s).length := by
    have h := he.2.2.2.1
    rw [hs] at h
    simp only [lengthStep] at h
    split_ifs at h with h1
    rwa [lengths_get] at h1
  cases s with
  | left =>
    simp only [bridgeList] at hp
    have h1 := (List.getElem?_eq_some_iff.1 hp).1
    simp only [List.length_reverse, List.length_drop] at h1
    rw [List.getElem?_reverse (by simpa using h1), List.getElem?_drop, List.length_drop] at hp
    exact ⟨_, hp, by omega, by simp only [pos]; omega⟩
  | right =>
    simp only [bridgeList] at hp
    have h1 := (List.getElem?_eq_some_iff.1 hp).1
    simp only [List.length_drop] at h1
    rw [List.getElem?_drop] at hp
    exact ⟨_, hp, by omega, by simp only [pos]; omega⟩

theorem side_unique {b : SlotFrame} (hb : b.Valid) {s s' : F14.Side} {h h' v : ℕ} (h1 : (b.sideList s)[h]? = some v)
    (h2 : (b.sideList s')[h']? = some v) : s = s' ∧ h = h' := by
  have h3 := (List.nodup_cons.1 hb).2
  rw [List.nodup_append] at h3
  obtain ⟨h4, h5, h6⟩ := h3
  rw [List.nodup_append] at h4
  have m1 := List.mem_of_getElem? h1
  have m2 := List.mem_of_getElem? h2
  have key : ∀ {l : List ℕ}, l.Nodup → l[h]? = some v → l[h']? = some v → h = h' := fun hl a a' =>
    (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 hl).1 (a.trans a'.symm)
  cases s <;> cases s'
  · exact ⟨rfl, key h4.1 h1 h2⟩
  · exact (h6 _ (List.mem_append_left _ m1) v (List.mem_reverse.2 m2) rfl).elim
  · exact (h6 _ (List.mem_append_left _ m2) v (List.mem_reverse.2 m1) rfl).elim
  · exact ⟨rfl, key (List.nodup_reverse.1 h5) h1 h2⟩

section
variable (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length)
include hc h0

/-- An entry stays on the boundary after one step exactly if it is below the new length; or it is the new active slot. -/
theorem step_side {l : ℕ} {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n (l + 1) = some w) {s : F14.Side} {h v : ℕ}
    (hv : (z.frame.sideList s)[h]? = some v) :
    v ∈ w.disk.boundary ↔ h < (w.frame.sideList s).length ∨ v = w.frame.active := by
  have vz := valid_state hc h0 hz
  have vw := valid_state hc h0 hw
  have hlt := (List.getElem?_eq_some_iff.1 hv).1
  have hlow : low x n l (l + 1) s = min (z.frame.sideList s).length (w.frame.sideList s).length := by
    rw [low_succ le_rfl, low_self, sideLen_eq hz, sideLen_eq hw]
  constructor
  · intro hm
    rcases (mem_boundary vw).1 hm with h1 | h1 | ⟨s', h', h1⟩
    · exact .inr h1
    · obtain ⟨y, hy⟩ : ∃ y, mosaicState x n 0 = some y := ⟨_, P874.requestState_zero hc⟩
      rw [target_state hc hy hw, ← target_state hc hy hz] at h1
      exact (target_side vz.2.1 hv h1).elim
    · have h2 := side_old hc h0 (Nat.le_succ l) hz hw h1
      have h3 := h2.1.1 ((mem_boundary vz).2 (.inr (.inr ⟨s, h, hv⟩)))
      obtain ⟨rfl, rfl⟩ := side_unique vz.2.1 (h2.2 h3) hv
      exact .inl (List.getElem?_eq_some_iff.1 h1).1
  · rintro (h1 | rfl)
    · exact (mem_boundary vw).2 (.inr (.inr ⟨s, h, side_new hc h0 (Nat.le_succ l) hz hw hv (by rw [hlow]; omega)⟩))
    · exact (mem_boundary vw).2 (.inl rfl)

/-- **What a bridge consumes**: the active slot and the paired one. -/
theorem bridge_eats {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e)
    {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) :
    (z.frame.active ∉ e.after.disk.boundary ++ e.child.boundary) ∧
    (e.after.frame.sideList s).length + 2 + j = (z.frame.sideList s).length ∧
    (∀ s', s' ≠ s → (e.after.frame.sideList s').length = (z.frame.sideList s').length) ∧
    ∀ (s' : F14.Side) (h v : ℕ), (z.frame.sideList s')[h]? = some v →
      (v ∉ e.after.disk.boundary ++ e.child.boundary ↔ s' = s ∧ h = (e.after.frame.sideList s).length + 1) := by
  obtain ⟨z', hz', hpe, -, hx, hw⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have vz := hpe.1
  have hl : (e.after.frame.sideList s).length + 2 + j = (z.frame.sideList s).length ∧
      ∀ s', s' ≠ s → (e.after.frame.sideList s').length = (z.frame.sideList s').length := by
    have h := hpe.2.2.2.1
    rw [hs] at h
    simp only [lengthStep] at h
    split_ifs at h with h1
    have h := Option.some.inj h
    simp only [← lengths_get, ← h] at h1 ⊢
    refine ⟨?_, fun s' hs' => ?_⟩
    · cases s <;> simp only [SideLengths.set, SideLengths.get] at h1 ⊢ <;> omega
    · cases s <;> cases s' <;> first | exact absurd rfl hs' | rfl
  have ha : (z.frame.sideList s)[(e.after.frame.sideList s).length]? = some e.after.frame.active := by
    have h := hpe.2.2.1
    have hm := hpe.2.2.2.2
    rw [hs] at hm
    cases hi : e.instruction with
    | face => rw [hi] at hm; exact hm.elim
    | bridge s1 j1 p1 =>
      rw [hi] at hm h
      obtain ⟨rfl, rfl, -⟩ := hm
      simp only [applySlot, bridgeSlots] at h
      split_ifs at h with h1 h2
      obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a, h3, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h with h4
      have h5 : e.after.frame.active = a := by rw [← Option.some.inj h]; cases s <;> rfl
      rw [h5, ← h3]; congr 1; omega
  have slot : ∀ {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} {v}, v ∈ D.boundary → ∃ d ∈ range D.dart, sideNumber d = v := by
    intro D v hv
    obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem D).1 hv
    exact ⟨_, ⟨d, rfl⟩, hd⟩
  refine ⟨fun h => ?_, hl.1, hl.2, fun s' h v hv => ?_⟩
  · rcases List.mem_append.1 h with h | h <;> obtain ⟨d, hd, h1⟩ := slot h
    · exact hx.slot d (.inr hd) h1
    · exact hx.slot d (.inl hd) h1
  · have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hst := step_side hc h0 hz hw hv
    have hch : v ∈ e.child.boundary ↔ s' = s ∧ (z.frame.sideList s).length ≤ h + j := by
      constructor
      · intro hm
        obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hm
        obtain ⟨h', h1, h2, -⟩ := child_rim hpe hs hp 0
        obtain ⟨rfl, rfl⟩ := side_unique vz.2.1 h1 hv
        exact ⟨rfl, h2⟩
      · rintro ⟨rfl, h2⟩
        rw [bridgeBoundaries_of _ x.2.1 z e hpe s' j hs]
        have h3 : v ∈ (z.frame.sideList s').drop ((z.frame.sideList s').length - j) :=
          List.mem_iff_getElem?.2 ⟨h - ((z.frame.sideList s').length - j), by rw [List.getElem?_drop, ← hv]; congr 1; omega⟩
        cases s' with
        | left => exact List.mem_reverse.2 h3
        | right => exact h3
    rw [List.mem_append, hst, hch]
    by_cases h1 : s' = s
    · subst h1
      have h2 : v = e.after.frame.active ↔ h = (e.after.frame.sideList s').length := by
        constructor
        · rintro rfl; exact (side_unique vz.2.1 hv ha).2
        · rintro rfl; exact Option.some.inj (hv.symm.trans ha)
      rw [h2]
      have := hl.1
      simp only [true_and]
      omega
    · have := hl.2 s' h1
      simp only [h1, false_and, or_false, iff_false, not_not]
      exact .inl (by omega)

/-- **What a face step consumes**: the active slot only, if the exposed face has two or more letters. -/
theorem face_eats {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e)
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) (h2 : 2 ≤ runs.length) :
    (z.frame.active ∉ e.after.disk.boundary ++ e.child.boundary) ∧
    (e.after.frame.sideList s).length + 2 = (z.frame.sideList s).length + runs.length ∧
    (∀ s', s' ≠ s → (e.after.frame.sideList s').length = (z.frame.sideList s').length) ∧
    ∀ (s' : F14.Side) (h v : ℕ), (z.frame.sideList s')[h]? = some v → v ∈ e.after.disk.boundary := by
  obtain ⟨z', hz', hpe, -, hx, hw⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have hl : (e.after.frame.sideList s).length + 2 = (z.frame.sideList s).length + runs.length ∧
      ∀ s', s' ≠ s → (e.after.frame.sideList s').length = (z.frame.sideList s').length := by
    have h := hpe.2.2.2.1
    rw [hs] at h
    simp only [lengthStep] at h
    split_ifs at h with h1
    have h := Option.some.inj h
    simp only [← lengths_get, ← h] at h1 ⊢
    refine ⟨?_, fun s' hs' => ?_⟩
    · cases s <;> simp only [SideLengths.set, SideLengths.get] at h1 ⊢ <;> omega
    · cases s <;> cases s' <;> first | exact absurd rfl hs' | rfl
  refine ⟨fun h => ?_, hl.1, hl.2, fun s' h v hv => ?_⟩
  · rcases List.mem_append.1 h with h | h <;> obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem _).1 h
    · exact hx.slot _ (.inr ⟨d, rfl⟩) hd
    · exact hx.slot _ (.inl ⟨d, rfl⟩) hd
  · have hlt := (List.getElem?_eq_some_iff.1 hv).1
    refine (step_side hc h0 hz hw hv).2 (.inl ?_)
    by_cases h1 : s' = s
    · subst h1; have := hl.1; omega
    · have := hl.2 s' h1; omega
end

end CriticalFK.P1647
