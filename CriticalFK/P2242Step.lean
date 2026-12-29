import CriticalFK.P2242Ring
import CriticalFK.P2051Chain

/-! P2242: labels at the end of a sweep. The step after which a side stays longer than y is a face; it makes the label at height y, and the labels which it makes at
heights y and y + d lie in a slice of its ring of length d + 1 (`step_slice`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2242
open I01 S03 S08 P799 P961 P965 P872

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem lt_low {l l' y : ℕ} {s : F14.Side} (hl : l ≤ l') (h : ∀ k, l ≤ k → k ≤ l' → y < sideLen x n k s) : y < low x n l l' s := by
  obtain ⟨q, q1, q2, q3⟩ := Nat.sInf_mem (s := {k | ∃ q, l ≤ q ∧ q ≤ l' ∧ k = sideLen x n q s}) ⟨_, l, le_rfl, hl, rfl⟩
  have : low x n l l' s = sideLen x n q s := q3
  rw [this]; exact h q q1 q2

/-- All flags of the label at height y of the side s, at the state number l. -/
def lab (x : PalmSample) (n : S12.Address) (l : ℕ) (s : F14.Side) (y : ℕ) : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  {q | ∃ w u, mosaicState x n l = some w ∧ (w.frame.sideList s)[y]? = some u ∧ q ∈ Lab (ST1.representative x.2.1.1.1) u}

theorem lab_eq {l : ℕ} {s : F14.Side} {y u : ℕ} {w} (hw : mosaicState x n l = some w) (hu : (w.frame.sideList s)[y]? = some u) :
    lab x n l s y = Lab (ST1.representative x.2.1.1.1) u := by
  ext q
  constructor
  · rintro ⟨w', u', h1, h2, h3⟩
    cases hw.symm.trans h1; cases hu.symm.trans h2; exact h3
  · exact fun h => ⟨w, u, hw, hu, h⟩

theorem slice_mono {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (lo hi : ℕ) {N : ℕ} (hN : ∀ i, r.baseIndex i < N) : r.slice lo hi ⊆ r.slice 0 N := by
  refine iUnion₂_subset fun t ht => ?_
  obtain ⟨i, -, -, h⟩ := ht
  exact subset_iUnion₂_of_subset t ⟨i, Nat.zero_le _, hN i, h⟩ subset_rfl

/-- A side gets longer only by a face. -/
theorem up_face {z e} (h : IsPeelEvent x.2.1 z e) {s : F14.Side} (hs : (z.frame.sideList s).length < (e.after.frame.sideList s).length) : ∃ s' runs, e.step = .face s' runs := by
  cases hst : e.step with
  | face s' runs => exact ⟨s', runs, rfl⟩
  | bridge s' j =>
    exfalso
    have k := h.2.2.2.1
    rw [hst] at k
    simp only [S08.lengthStep] at k
    split_ifs at k
    have k := Option.some.inj k
    have k1 := congrArg S08.SideLengths.left k
    have k2 := congrArg S08.SideLengths.right k
    cases s <;> cases s' <;> simp only [S08.SideLengths.set, S08.SideLengths.get, S08.SlotFrame.lengths, S08.SlotFrame.sideList] at k1 k2 hs <;> omega

/-- **The step which makes the heights y and y + d.** -/
theorem step_slice (hc : mosaicCaller x n = some c) {i l' : ℕ} (hi : i < l') {w} (hw : mosaicState x n l' = some w) {s : F14.Side} {y d : ℕ}
    (h1 : sideLen x n i s ≤ y) (h2 : ∀ k, i < k → k ≤ l' → y + d < sideLen x n k s) :
    ∃ z e, mosaicState x n i = some z ∧ (mosaicTrace x n)[i]? = some e ∧ (∃ s' runs, e.step = .face s' runs) ∧
      ∃ lo hi, hi ≤ lo + (d + 1) ∧ lab x n l' s y ⊆ (facePanel x.2.1 z e).slice lo hi ∧ lab x n l' s (y + d) ⊆ (facePanel x.2.1 z e).slice lo hi := by
  have hl := P1374.state_length (by rw [hw]; rfl : (mosaicState x n l').isSome)
  have h0 : 0 < (mosaicTrace x n).length := by omega
  have he := List.getElem?_eq_getElem (show i < (mosaicTrace x n).length by omega)
  generalize (mosaicTrace x n)[i] = e at he
  obtain ⟨z, hz, hev, hx, -, hz'⟩ := step_data hc he
  have L0 := P1647.sideLen_eq hz s
  have L1 := P1647.sideLen_eq hz' s
  have g := h2 (i+1) (Nat.lt_succ_self _) hi
  obtain ⟨s', runs, hst⟩ := up_face hev (s := s) (by omega)
  have ht : z.frame.target = e.after.frame.target := by
    have t0 := P874.requestState_zero hc
    exact (P1647.target_state hc t0 hz).trans (P1647.target_state hc t0 hz').symm
  -- the entries at the end stand there after the step
  have old : ∀ m ≤ d, ∀ v, (w.frame.sideList s)[y+m]? = some v → (e.after.frame.sideList s)[y+m]? = some v := fun m hm v hv =>
    (P1647.side_old hc h0 (show i + 1 ≤ l' by omega) hz' hw hv).2 (lt_low hi fun k k1 k2 => by have := h2 k (by omega) k2; omega)
  have new : ∀ m ≤ d, ∀ v, (e.after.frame.sideList s)[y+m]? = some v → v ∉ z.disk.boundary := fun m hm v hv hb => by
    have a1 := (P1647.side_old hc h0 (Nat.le_succ i) hz hz' hv).1.1 hb
    have a2 := P1647.low_le (x := x) (n := n) le_rfl (Nat.le_succ i) s
    omega
  have hl' : y + d < (w.frame.sideList s).length := by rw [← P1647.sideLen_eq hw s]; exact h2 l' hi le_rfl
  have hu := List.getElem?_eq_getElem (l := w.frame.sideList s) (show y < _ by omega)
  have hv := List.getElem?_eq_getElem hl'
  obtain ⟨lo, hi', b1, b2, b3⟩ := made_slice hev hx hst ht (s := s) (y := y) (d := d) (old 0 (Nat.zero_le _) _ hu) (old d le_rfl _ hv) new
  exact ⟨z, e, hz, he, ⟨s', runs, hst⟩, lo, hi', b1, (lab_eq hw hu).trans_subset b2, (lab_eq hw hv).trans_subset b3⟩

/-- The label lies in what the step takes off. -/
theorem step_explored (hc : mosaicCaller x n = some c) {a : S12.Address} (hf : mosaicCaller x n = finiteCaller x a) {i l' : ℕ} (hi : i < l') {w} (hw : mosaicState x n l' = some w)
    {s : F14.Side} {y : ℕ} (h1 : sideLen x n i s ≤ y) (h2 : ∀ k, i < k → k ≤ l' → y < sideLen x n k s) : lab x n l' s y ⊆ exploredCell x a i (i+1) := by
  obtain ⟨z, e, hz, he, ⟨s', runs, hst⟩, lo, hi', -, b2, -⟩ := step_slice hc hi hw (d := 0) h1 h2
  intro q hq
  refine ⟨i, e, le_rfl, Nat.lt_succ_self _, by rw [← P1374.trace_same hf]; exact he, .inr ⟨z, by rw [← P873.state_same hf]; exact hz, ?_⟩⟩
  unfold exposedOperation
  rw [hst]
  exact .inl (slice_mono _ lo hi' (P872.panel_bound hst) (b2 hq))

section scene
open P1856 P2051 P2129
variable {S : Scene}

theorem touch_lab {u v : ℕ} (h : Touch S u v) : (S.real.placement '' Lab S.map u ∩ S.real.placement '' Lab S.map v).Nonempty := by
  obtain ⟨t, t', h1, h2, q, ⟨p, hp, rfl⟩, h4⟩ := h
  obtain ⟨p', hp', e⟩ := h4
  exact ⟨_, ⟨p, ⟨t, h1, hp⟩, rfl⟩, p', ⟨t', h2, hp'⟩, e⟩

/-- A triangle is as small as its two flags. -/
theorem lab_small {η : ℝ} (hF : S.Fine η) (u : ℕ) : ∀ q ∈ S.real.placement '' Lab S.map u, ∀ q' ∈ S.real.placement '' Lab S.map u, dist q q' ≤ 2 * η := by
  rintro _ ⟨p, ⟨t, h1, h2⟩, rfl⟩ _ ⟨p', ⟨t', h3, h4⟩, rfl⟩
  obtain ⟨r, r1, r2⟩ : (S.tile t ∩ S.tile t').Nonempty := by
    rcases label_cases S (t := t) (u := t') (h1.trans h3.symm) with rfl | rfl
    · rw [inter_self]; exact tile_nonempty S t'
    · exact tile_across S t _
  have a1 := hF t _ ⟨p, h2, rfl⟩ r r1
  have a2 := hF t' r r2 _ ⟨p', h4, rfl⟩
  linarith [dist_triangle (S.real.placement p) r (S.real.placement p')]
end scene
end CriticalFK.P2242
#print axioms CriticalFK.P2242.step_slice
#print axioms CriticalFK.P2242.step_explored
#print axioms CriticalFK.P2242.lab_small
