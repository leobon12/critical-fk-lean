import CriticalFK.P965Moves
import CriticalFK.P964Pool
import CriticalFK.P1645Finite

/-! P1337: the place of an old slot in the rim of its birth, read from the first frame of a caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1337
open I01 S08 P965

/-- In the list `R` the entries of `E` which stand in the frame `f` have the places which they have in a rim that starts at the
active slot, up to the shift `F`. -/
def Placed (R E : List ℕ) (f : SlotFrame) (F : ℤ) : Prop :=
  ∀ u ∈ E, (u = f.target → (R.idxOf u : ℤ) = f.left.length + 1 + F) ∧
    (∀ g : ℕ, f.left[g]? = some u → (R.idxOf u : ℤ) = f.left.length - g + F) ∧
    ∀ g : ℕ, f.right[g]? = some u → (R.idxOf u : ℤ) = f.left.length + 2 + g + F

theorem idx_of {R : List ℕ} (hR : R.Nodup) {k u : ℕ} (h : R[k]? = some u) : R.idxOf u = k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact hR.idxOf_getElem k hk

theorem frame_target {B : List ℕ} {S T : ℕ} (hT : T < B.length) : some (frameAt B S T).target = B[T]? := by
  have h0 : (B.rotate (T % B.length))[0]? = B[T]? := by
    rw [List.getElem?_rotate (by omega), Nat.mod_eq_of_lt hT, Nat.zero_add, Nat.mod_eq_of_lt hT]
  simp only [frameAt]
  rw [h0, List.getElem?_eq_getElem hT]; rfl

theorem frame_left {B : List ℕ} {S T : ℕ} (hT : T < B.length) :
    (frameAt B S T).left.length = B.length - ((S + B.length - T) % B.length + 1) := by
  simp [frameAt, Nat.mod_eq_of_lt hT]

/-- The slot number `q` behind the active one has the place `q + F`: the frame version. -/
theorem placed_of {B R E : List ℕ} {S T : ℕ} (hS : S < B.length) (hT : T < B.length) (hne : S ≠ T) {F : ℤ}
    (h : ∀ u ∈ E, ∀ q < B.length, B[(S + q) % B.length]? = some u → (R.idxOf u : ℤ) = q + F) :
    Placed R E (frameAt B S T) F := by
  have hp : 0 < B.length := by omega
  have hL := frame_left (S := S) hT
  set p := B.length with hpd
  have hs : ((S + p - T) % p = S - T ∧ T ≤ S) ∨ ((S + p - T) % p = S + p - T ∧ S < T) := by
    rcases Nat.lt_or_ge S T with h1 | h1
    · exact .inr ⟨Nat.mod_eq_of_lt (by omega), h1⟩
    · refine .inl ⟨?_, h1⟩
      rw [show S + p - T = S - T + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have wrap : ∀ a b k : ℕ, a = b + k * p → a % p = b % p := fun a b k h => by rw [h, Nat.add_mul_mod_self_right]
  intro u hu
  refine ⟨fun h1 => ?_, fun g h1 => ?_, fun g h1 => ?_⟩
  · have h2 := frame_target (S := S) hT
    rw [← h1] at h2
    have hq : (frameAt B S T).left.length + 1 < p := by omega
    have := h u hu _ hq (by
      rw [h2]; congr 1
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [hL, h3]
      · rw [wrap _ T 1 (by omega), Nat.mod_eq_of_lt hT]
      · rw [show S + (p - (S + p - T + 1) + 1) = T by omega, Nat.mod_eq_of_lt hT])
    rw [this]; push_cast; ring
  · have hg : g < ((frameAt B S T).sideList .left).length := (List.getElem?_eq_some_iff.mp h1).1
    have h2 := first_left hT hg
    rw [show ((frameAt B S T).sideList .left)[g]? = some u from h1] at h2
    have hg' : g < (frameAt B S T).left.length := hg
    have := h u hu ((frameAt B S T).left.length - g) (by omega) (by
      rw [h2]; congr 1
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [hL, h3] at hg' ⊢
      · exact congrArg (· % p) (by omega)
      · rw [wrap (T + p - 1 - g) (S + (p - (S + p - T + 1) - g)) 1 (by omega)])
    rw [this, Nat.cast_sub hg'.le]
  · have hg : g < ((frameAt B S T).sideList .right).length := (List.getElem?_eq_some_iff.mp h1).1
    have h2 := first_right hT hg
    rw [show ((frameAt B S T).sideList .right)[g]? = some u from h1] at h2
    have hg' : g + 1 < (S + p - T) % p := by
      simp only [frameAt, SlotFrame.sideList, List.length_drop, List.length_take, List.length_rotate, Nat.mod_eq_of_lt hT, ← hpd] at hg
      omega
    have := h u hu ((frameAt B S T).left.length + 2 + g) (by omega) (by
      rw [h2]; congr 1
      rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [hL, h3] at *
      · rw [wrap (S + (p - (S - T + 1) + 2 + g)) (T + 1 + g) 1 (by omega)]
      · exact congrArg (· % p) (by omega))
    rw [this]; push_cast; ring

variable {x : PalmSample} {n : S12.Address}

/-- The place of the target of a caller in the rim of its birth. -/
def markOf (x : PalmSample) (n : S12.Address) : ℤ :=
  ((mosaicCaller x n).map fun c => ((c.originalRim.idxOf ((c.target x.2.1).getD c.active) : ℕ) : ℤ)).getD 0

/-- `Placed` at the first state of a caller. -/
def PlacedAt (x : PalmSample) (n : S12.Address) (F : ℤ) : Prop :=
  ∀ c z, mosaicCaller x n = some c → mosaicState x n 0 = some z → Placed c.originalRim c.eligible z.frame F

/-- The first frame of a caller with a target. -/
theorem first_frame {c u} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) :
    mosaicState x n 0 = some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf u)⟩ ∧
      c.disk.boundary.idxOf u < c.disk.boundary.length ∧ c.sourceIndex < c.disk.boundary.length ∧
      c.sourceIndex ≠ c.disk.boundary.idxOf u ∧ u ∈ c.eligible ∧ c.disk.boundary[c.disk.boundary.idxOf u]? = some u := by
  have K := P964.clear_mosaic n hc
  obtain ⟨h1, h2⟩ := P656.target_spec hu
  have h3 := ((K.el u).1 h1).2
  have hT := List.idxOf_lt_length_iff.2 h3
  have h4 := List.getElem?_idxOf h3
  have hS : c.sourceIndex < c.disk.boundary.length := by
    rcases K.shape with ⟨-, D, b, rfl⟩ | ⟨-, h⟩
    · rcases (P656.fresh_valid D K.inj b).2.2 with h | h
      · rw [P656.boundary_length]; exact h
      · rw [P656.boundary_length] at hT; exact absurd hT (by rw [h]; omega)
    · rw [h]; omega
  refine ⟨by simp [mosaicState, hc, hu], hT, hS, fun h => h2 ?_, h1, h4⟩
  unfold FanCaller.active
  rw [h, h4]; rfl

/-- **The left length at birth** is the mark of the target, minus one, minus the shift. -/
theorem left_of {F : ℤ} (hF : PlacedAt x n F) {c u} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) :
    markOf x n = sideLen x n 0 .left + 1 + F := by
  obtain ⟨h1, h2, -, -, h3, h4⟩ := first_frame hc hu
  have := (hF c _ hc h1 u h3).1 (Option.some.inj ((frame_target h2).trans h4)).symm
  simpa [markOf, hc, hu, sideLen, h1, SlotFrame.sideList] using this

/-- A fresh caller: the rim of the birth starts at the source. -/
theorem placed_fresh {c u} (hc : mosaicCaller x n = some c) (hu : c.target x.2.1 = some u) (hf : c.fresh = true) : PlacedAt x n 0 := by
  intro c' z hc' hz
  cases hc.symm.trans hc'
  obtain ⟨h1, h2, h3, h4, -, -⟩ := first_frame hc hu
  cases h1.symm.trans hz
  have K := P964.clear_mosaic n hc
  refine placed_of h3 h2 h4 fun v _ q hq hv => ?_
  rcases K.shape with ⟨-, D, b, rfl⟩ | ⟨h, -⟩
  · rw [idx_of K.nodup (k := q)]
    · simp
    · change (D.boundary.rotate _)[q]? = _
      exact (List.getElem?_rotate (l := D.boundary) hq).trans (by rw [Nat.add_comm]; exact hv)
  · rw [hf] at h; cases h

/-- **The shift of a bridge child** from the shift of its parent. -/
theorem placed_child {l : ℕ} {F : ℤ} {c z e s k n'} (hF : PlacedAt x n F) (hc : mosaicCaller x n = some c) (hz : mosaicState x n l = some z)
    (he : (mosaicTrace x n)[l]? = some e) (hs : e.step = .bridge s k) (hn' : mosaicCaller x n' = some (detachedCaller x.2.1 c e))
    (hf : (detachedCaller x.2.1 c e).fresh = false) {u} (hu : (detachedCaller x.2.1 c e).target x.2.1 = some u) :
    PlacedAt x n' (match s with
      | .left => F + sideLen x n 0 .left - sideLen x n l .left + 1
      | .right => F + sideLen x n 0 .left + 2 + sideLen x n l .right - k) := by
  -- the parent at the start and at the step
  have ht : ∃ v, c.target x.2.1 = some v := by
    cases hv : c.target x.2.1 with
    | none => simp [mosaicTrace, hc, callerTrace, hv] at he
    | some v => exact ⟨v, rfl⟩
  obtain ⟨v, hv⟩ := ht
  obtain ⟨p1, p2, -, -, -, -⟩ := first_frame hc hv
  have Kc := P964.clear_mosaic n hc
  obtain ⟨z', hz', hpe, -⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  have hpos : 0 < c.disk.filling.1 := by rw [← P656.boundary_length]; omega
  obtain ⟨-, S1, S2⟩ := survive hc p1 hpos Kc.inj l (w := z) (by rw [Nat.zero_add]; exact hz)
    (by have := (List.getElem?_eq_some_iff.mp he).1; omega)
  have P0 := hF c _ hc p1
  have hlen : (e.child.boundary).length = k := by rw [P656.boundary_length]; exact (P1645.step_lengths hz he).1 s k hs
  have hB := P799.bridgeBoundaries_of _ _ z e hpe s k hs
  -- an old slot keeps its height
  have old : ∀ (s : F14.Side) (g w : ℕ), w ∈ c.eligible → (z.frame.sideList s)[g]? = some w →
      ((frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf v)).sideList s)[g]? = some w := by
    intro s g w hw hg
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hg
    have h1 := ((S1 s).2 g hl).1 ((Kc.el _).1 hw).2
    rw [← S2 s g h1]; exact hg
  have hL : (sideLen x n 0 .left : ℤ) = (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf v)).left.length := by
    simp [sideLen, p1, SlotFrame.sideList]
  have hLs : ∀ s, sideLen x n l s = (z.frame.sideList s).length := fun s => by simp [sideLen, hz]
  -- the child
  rcases P957.detached_shape x.2.1 c e with ⟨pos, h⟩ | ⟨-, h⟩
  · rw [h] at hf; cases hf
  intro c' y hc' hy
  cases hn'.symm.trans hc'
  obtain ⟨q1, q2, q3, q4, -, -⟩ := first_frame hn' hu
  cases q1.symm.trans hy
  refine placed_of q3 q2 q4 fun w hw q hq hwq => ?_
  rw [h] at hw hq hwq ⊢
  dsimp only at hw hq hwq ⊢
  have hw' : w ∈ c.eligible := (List.mem_filter.1 hw).1
  rw [Nat.zero_add, Nat.mod_eq_of_lt hq, hB] at hwq
  rw [hlen] at hq
  have hkb : k ≤ (z.frame.sideList s).length := by
    have := hlen
    rw [hB] at this
    cases s <;> simp only [P799.bridgeList, List.length_reverse, List.length_drop] at this <;> omega
  cases s with
  | left =>
    simp only [P799.bridgeList] at hwq
    rw [List.getElem?_reverse (by rw [List.length_drop]; omega), List.getElem?_drop, List.length_drop] at hwq
    have h1 := (P0 w hw').2.1 _ (old .left _ w hw' hwq)
    have e1 := hLs .left
    rw [h1, ← hL]
    dsimp only
    rw [e1]
    have : (z.frame.sideList .left).length - k + ((z.frame.sideList .left).length - ((z.frame.sideList .left).length - k) - 1 - q) =
      (z.frame.sideList .left).length - 1 - q := by omega
    rw [this]
    push_cast [show 1 + q ≤ (z.frame.sideList .left).length by omega, Nat.sub_sub]
    ring
  | right =>
    simp only [P799.bridgeList] at hwq
    rw [List.getElem?_drop] at hwq
    have h1 := (P0 w hw').2.2 _ (old .right _ w hw' hwq)
    have e1 := hLs .right
    rw [h1, ← hL]
    dsimp only
    rw [e1]
    push_cast [hkb]
    ring

end CriticalFK.P1337

#print axioms CriticalFK.P1337.placed_child
