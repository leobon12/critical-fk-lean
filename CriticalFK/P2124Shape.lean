import CriticalFK.P2124Window
import CriticalFK.P964Pool
import CriticalFK.P874Trace

/-! P2124: a bridge disk of a sweep keeps one window of the old rim; the ends of the window and the places on the disk, from the state at
the start of the sweep and the word of the sweep. No limit. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2124
open I01 S03 S08 S48 P656 P799 P1230

theorem get_clamp (n b : SideLengths) (s : F14.Side) : (clamp n b).get s = min (n.get s) (b.get s) := by cases s <;> rfl

/-- The number of old slots which stay on a side, from the smallest length of the side. -/
theorem kept_min (s : F14.Side) : ∀ (w : List F14.Step) (b n : SideLengths) (m : ℕ), (∀ s, n.get s ≤ b.get s) →
    (kept b n w m).get s = min (n.get s) ((kept b b w m).get s)
  | w, b, n, 0, hn => by
    have e : ∀ n, kept b n w 0 = n := fun n => by cases w <;> rfl
    rw [e, e, min_eq_left (hn s)]
  | [], b, n, m + 1, hn => by simp only [kept]; rw [min_eq_left (hn s)]
  | a :: w, b, n, m + 1, hn => by
    simp only [kept]
    cases h : lengthStep b a with
    | none => simp only []; rw [min_eq_left (hn s)]
    | some c =>
      simp only []
      rw [kept_min s w c (clamp n c) m fun s => by rw [get_clamp]; exact min_le_right _ _,
        kept_min s w c (clamp b c) m fun s => by rw [get_clamp]; exact min_le_right _ _, get_clamp, get_clamp]
      have := hn s
      omega

/-- How far the side s went below its length at the start, before step i. -/
def lowOf (b : SideLengths) (w : List F14.Step) (i : ℕ) (s : F14.Side) : ℕ := b.get s - (kept b b w i).get s

/-- The same for the slots behind a bridge of size j at step i. -/
def landOf (b : SideLengths) (w : List F14.Step) (i j : ℕ) (s : F14.Side) : ℤ :=
  b.get s - (((runLengths b (w.take i)).map fun c => (c.get s : ℤ)).getD 0 - j)

/-- The distance from the active slot to the old slots along the side s: st slots in front of them, or per - (st + n) behind. -/
def outOf (st n per : ℕ) : F14.Side → ℕ
  | .left => max st 1 - 1
  | .right => per - (st + n)

/-- First and last old slot of the disk, as places on the old rim, and the shift to the places on the disk. -/
def cutLo (lo st per : ℕ) (p0 : ℕ) (land : ℤ) : F14.Side → ℤ
  | .left => lo + p0 - st + 1
  | .right => per - land + lo - st
def cutHi (lo st per : ℕ) (p0 : ℕ) (land : ℤ) : F14.Side → ℤ
  | .left => lo + land - st + 1
  | .right => per - p0 + lo - st
def cutShift (lo st per : ℕ) (j : ℕ) (land : ℤ) : F14.Side → ℤ
  | .left => j - land - 1 + st - lo
  | .right => land - per + st - lo

/-- The place, from the active slot on, of the slot number m of a side. -/
def spotOf (L m : ℕ) : F14.Side → ℤ
  | .left => L - m
  | .right => L + 2 + m

section
variable {k : ℕ} {x : FiniteSample k}

/-- **The window of a bridge disk.** -/
theorem child_cut {E rim : List ℕ} {fuel : ℕ} {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) (ho : OldBoundary E z.disk)
    (ht : z.frame.target ∈ E) (hrim : rim.Nodup) (hE : ∀ u ∈ E, u ∈ rim) {lo n st : ℕ}
    (h1 : ∀ i a, 0 < i → (P1192.pointed z)[i]? = some a → (a ∈ E ↔ st ≤ i ∧ i < st + n))
    (h2 : ∀ i a, i < n → (P1192.pointed z)[st + i]? = some a → rim.idxOf a = lo + i) (h3 : st + n ≤ (P1192.pointed z).length)
    {i : ℕ} {e} (he : (peelTrace x fuel z)[i]? = some e) {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) :
    let w := (peelTrace x fuel z).map (·.step)
    let p0 := max (outOf st n (P1192.pointed z).length s) (lowOf z.frame.lengths w i s)
    let land := landOf z.frame.lengths w i j s
    e.child.filling.1 = j ∧ land ≤ z.frame.lengths.get s ∧
      (∀ u, u ∈ E ∧ u ∈ e.child.boundary ↔ ∃ r : ℕ, rim[r]? = some u ∧ cutLo lo st (P1192.pointed z).length p0 land s ≤ r ∧
        (r : ℤ) < cutHi lo st (P1192.pointed z).length p0 land s ∧
        (e.child.boundary.idxOf u : ℤ) = r + cutShift lo st (P1192.pointed z).length j land s) ∧
      ∀ r : ℤ, cutLo lo st (P1192.pointed z).length p0 land s ≤ r → r < cutHi lo st (P1192.pointed z).length p0 land s →
        ∃ u, u ∈ E ∧ u ∈ e.child.boundary ∧ rim[r.toNat]? = some u ∧ 0 ≤ r := by
  intro w p0 land
  rw [pointed_rim hz] at h1 h2 h3
  have hper : (P1192.pointed z).length = z.frame.left.length + z.frame.right.length + 2 := by
    rw [pointed_rim hz, frameRim_length]; rfl
  rw [← pointed_rim hz, hper] at h3
  obtain ⟨a1, a2, a3⟩ := prefix_of_arc h1 ht
  obtain ⟨b, b1, b2, b3, b4, b5, b6⟩ := child_window ho a3 he hs
  have hw : (peelTrace x fuel z).map (·.step) = w := rfl
  rw [hw] at b1 b4 b5 b6
  have hK := kept_min s w z.frame.lengths ⟨z.frame.left.length + 1 - max st 1, min z.frame.right.length (st + n - (z.frame.left.length + 2))⟩ i (fun s => by rw [lengths_get]; exact (a3 s).1)
  have hK0 := (kept_spec w z.frame.lengths z.frame.lengths i (fun _ => le_rfl) s).1
  have hland : land = z.frame.lengths.get s - ((b.get s : ℤ) - j) := by
    change landOf _ _ _ _ _ = _
    unfold landOf
    rw [show runLengths z.frame.lengths (w.take i) = some b from b1]; rfl
  have hKb : (kept z.frame.lengths z.frame.lengths w i).get s ≤ b.get s :=
    (kept_spec w z.frame.lengths z.frame.lengths i (fun _ => le_rfl) s).2.1 i le_rfl b b1
  have hp0' : p0 = max (outOf st n (P1192.pointed z).length s) (z.frame.lengths.get s - (kept z.frame.lengths z.frame.lengths w i).get s) := rfl
  generalize (kept z.frame.lengths ⟨z.frame.left.length + 1 - max st 1, min z.frame.right.length (st + n - (z.frame.left.length + 2))⟩
    w i).get s = K at b4 b5 b6 hK
  generalize (kept z.frame.lengths z.frame.lengths w i).get s = K0 at hK hK0 hKb hp0'
  have hp0 : p0 = max (outOf st n (z.frame.left.length + z.frame.right.length + 2) s) (z.frame.lengths.get s - K0) := by
    rw [hp0', hper]
  clear_value p0 land w
  -- the place on the rim of the slot number m
  have place : ∀ m u, m < K → (z.frame.sideList s)[m]? = some u → ∃ r : ℕ, rim[r]? = some u ∧
      (r : ℤ) = lo - st + spotOf z.frame.left.length m s := by
    intro m u hm hu
    have huE : u ∈ E := by
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 hu
      rw [← q2]; refine ((a3 s).2 m q1).2 ?_
      rw [hK] at hm; exact hm.trans_le (min_le_left _ _)
    have hidx : ∀ r, rim.idxOf u = r → rim[r]? = some u := fun r hr => hr ▸ List.getElem?_idxOf (hE u huE)
    rw [hK] at hm
    cases s with
    | left =>
      have hl := (List.getElem?_eq_some_iff.1 hu).1
      simp only [SlotFrame.sideList, SideLengths.get] at hl hm
      have h4 := P1232.rim_left z.frame hu
      obtain ⟨q, hq⟩ : ∃ q, z.frame.left.length - m = st + q := ⟨z.frame.left.length - m - st, by omega⟩
      rw [hq] at h4
      refine ⟨lo + q, hidx _ (h2 q u (by omega) h4), ?_⟩
      push_cast; simp only [spotOf]; omega
    | right =>
      have hl := (List.getElem?_eq_some_iff.1 hu).1
      simp only [SlotFrame.sideList, SideLengths.get] at hl hm
      have h4 := P1232.rim_right z.frame hu
      obtain ⟨q, hq⟩ : ∃ q, z.frame.left.length + 2 + m = st + q := ⟨z.frame.left.length + 2 + m - st, by omega⟩
      rw [hq] at h4
      refine ⟨lo + q, hidx _ (h2 q u (by omega) h4), ?_⟩
      push_cast; simp only [spotOf]; omega
  refine ⟨b3, by rw [hland]; omega, fun u => ?_, fun r r1 r2 => ?_⟩
  · rw [b5]
    constructor
    · rintro ⟨m, m1, m2, m3⟩
      obtain ⟨r, r1, r2⟩ := place m u m2 m3
      have hi := b6 m u m1 m2 m3
      have hl := (List.getElem?_eq_some_iff.1 m3).1
      refine ⟨r, r1, ?_⟩
      rw [hi, hp0, hland]
      rw [hK] at m2
      cases s <;> simp only [SlotFrame.sideList, SideLengths.get, cutLo, cutHi, cutShift, outOf, SlotFrame.lengths, hper, spotOf] at * <;> omega
    · rintro ⟨r, r1, r2, r3, r4⟩
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (r : ℤ) = lo - st + spotOf z.frame.left.length m s ∧
          b.get s - j ≤ m ∧ m < K ∧ m < (z.frame.sideList s).length := by
        rw [hp0, hland] at r2 r3
        cases s with
        | left =>
          simp only [SlotFrame.sideList, SideLengths.get, cutLo, cutHi, cutShift, outOf, SlotFrame.lengths, hper, spotOf] at *
          exact ⟨(lo - st + z.frame.left.length - r : ℤ).toNat, by omega, by omega, by omega, by omega⟩
        | right =>
          simp only [SlotFrame.sideList, SideLengths.get, cutLo, cutHi, cutShift, outOf, SlotFrame.lengths, hper, spotOf] at *
          exact ⟨(r - (lo - st + z.frame.left.length + 2) : ℤ).toNat, by omega, by omega, by omega, by omega⟩
      obtain ⟨m1, m2, m3, m4⟩ := hm
      obtain ⟨r', q1, q2⟩ := place m _ m3 (List.getElem?_eq_getElem m4)
      obtain rfl : r = r' := by
        have : (r : ℤ) = r' := m1.trans q2.symm
        exact_mod_cast this
      obtain rfl := Option.some.inj (r1.symm.trans q1)
      exact ⟨m, m2, m3, List.getElem?_eq_getElem m4⟩
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, r = lo - st + spotOf z.frame.left.length m s ∧
        b.get s - j ≤ m ∧ m < K ∧ m < (z.frame.sideList s).length := by
      rw [hp0, hland] at r1 r2
      cases s with
      | left =>
        simp only [SlotFrame.sideList, SideLengths.get, cutLo, cutHi, cutShift, outOf, SlotFrame.lengths, hper, spotOf] at *
        exact ⟨(lo - st + z.frame.left.length - r : ℤ).toNat, by omega, by omega, by omega, by omega⟩
      | right =>
        simp only [SlotFrame.sideList, SideLengths.get, cutLo, cutHi, cutShift, outOf, SlotFrame.lengths, hper, spotOf] at *
        exact ⟨(r - (lo - st + z.frame.left.length + 2) : ℤ).toNat, by omega, by omega, by omega, by omega⟩
    obtain ⟨m1, m2, m3, m4⟩ := hm
    obtain ⟨r', q1, q2⟩ := place m _ m3 (List.getElem?_eq_getElem m4)
    have hr : r = r' := m1.trans q2.symm
    have h5 := (b5 _).2 ⟨m, m2, m3, List.getElem?_eq_getElem m4⟩
    exact ⟨_, h5.1, h5.2, by rw [hr, Int.toNat_natCast]; exact q1, by omega⟩

/-- The rest of a trace is the trace of the state. -/
theorem rest_trace : ∀ (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) (l : ℕ) {y},
    P874.stateAt z (peelTrace x fuel z) l = some y → y.frame.target = z.frame.target ∧ ∃ fuel', (peelTrace x fuel z).drop l = peelTrace x fuel' y := by
  intro fuel z l
  induction l generalizing fuel z with
  | zero => intro y hy; simp only [P874.stateAt] at hy; cases hy; exact ⟨rfl, fuel, rfl⟩
  | succ l ih =>
    intro y hy
    cases fuel with
    | zero => simp [P874.stateAt, peelTrace] at hy
    | succ fuel =>
      cases hn : nextPeel x z with
      | none => simp [P874.stateAt, peelTrace, hn] at hy
      | some a =>
        have ht : peelTrace x (fuel + 1) z = a :: peelTrace x fuel a.after := by simp only [peelTrace, hn]
        have h1 : P874.stateAt a.after (peelTrace x fuel a.after) l = some y := by
          rw [ht] at hy
          cases l with
          | zero => simpa [P874.stateAt] using hy
          | succ l => simpa [P874.stateAt] using hy
        obtain ⟨h2, f, h3⟩ := ih fuel a.after h1
        exact ⟨h2.trans (applySlot_target (nextPeel_some hn).2.2.1), f, by rw [ht, List.drop_succ_cons]; exact h3⟩
end

/-- **The state at the start of a sweep.** -/
theorem start_state {x : PalmSample} {a : S12.Address} {d} (hd : mosaicCaller x a = some d) {l : ℕ} {z} (hz : mosaicState x a l = some z)
    {e} (he : (mosaicTrace x a)[l]? = some e) : z.Valid ∧ OldBoundary d.originalRim z.disk ∧ z.frame.target ∈ d.eligible ∧
      ∃ fuel, (mosaicTrace x a).drop l = peelTrace x.2.1 fuel z := by
  obtain ⟨y, y1, y2⟩ := P874.request_event hd he
  obtain rfl := Option.some.inj (y1.symm.trans hz)
  have hC := P964.clear_mosaic a hd
  rw [P874.requestState_eq hd] at hz
  rw [P874.requestTrace_eq hd] at hz he ⊢
  cases ht : d.target x.2.1 with
  | none => simp [callerTrace, ht] at he
  | some t =>
    have htr : callerTrace x.2.1 d = peelTrace x.2.1 (6 * (x.1 + 1) + 1) (P874.start x d) := by
      simp [callerTrace, ht, routeTrace, P874.start]
    rw [htr] at hz ⊢
    obtain ⟨h1, h2⟩ := rest_trace _ _ _ hz
    have hts := target_spec ht
    have htb : t ∈ d.disk.boundary := ((hC.el t).1 hts.1).2
    refine ⟨y2.1, ?_, ?_, h2⟩
    · cases l with
      | zero =>
        simp only [P874.stateAt] at hz
        rw [← Option.some.inj hz]; exact hC.rim
      | succ l =>
        simp only [P874.stateAt] at hz
        obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 hz
        refine (P1374.after_keep (x := x.2.1) (Q := P964.Rimmed (x := x.2.1) d.originalRim) (P964.rimmed_event _) hC.rim (e := e') ?_).2
        rw [htr]; exact List.mem_of_getElem? he'
    · rw [h1]
      have : (P874.start x d).frame.target = t := by
        simp only [P874.start, ht, Option.getD_some]
        rw [frameAt_target _ (List.idxOf_lt_length_iff.2 htb), List.getElem?_idxOf htb]; rfl
      rw [this]; exact hts.1

end CriticalFK.P2124
