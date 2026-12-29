import CriticalFK.P1291Events
import CriticalFK.P661Caller

/-! P1291: the frames towards two targets of one rim, seen from slot 0, and the side lengths of
two callers which start there. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1291
open I01 S03 S08 S48 P656 P659

theorem frameAt_split (a t : ℕ) (U W : List ℕ) :
    frameAt (a :: (U ++ t :: W)) 0 (U.length + 1) = ⟨t, a, U.reverse, W⟩ := by
  have h1 : (a :: (U ++ t :: W)).rotate (U.length + 1) = t :: W ++ (a :: U) := by
    have h : a :: (U ++ t :: W) = (a :: U) ++ (t :: W) := by simp
    rw [h, show U.length + 1 = (a :: U).length by simp, List.rotate_append_length_eq]
  have h2 : (U.length + 1) % (a :: (U ++ t :: W)).length = U.length + 1 :=
    Nat.mod_eq_of_lt (by simp)
  have h3 : (0 + (a :: (U ++ t :: W)).length - (U.length + 1)) % (a :: (U ++ t :: W)).length =
      (t :: W).length := by
    rw [Nat.mod_eq_of_lt] <;> simp only [List.length_cons, List.length_append] <;> omega
  unfold frameAt
  simp only [h2, h3, h1]
  have e0 : (t :: W ++ a :: U)[(t :: W).length]? = some a := by
    rw [List.getElem?_append_right le_rfl]; simp
  have e1 : (t :: W ++ a :: U).drop ((t :: W).length + 1) = U := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]; simp
  have e2 : (t :: W ++ a :: U).take (t :: W).length = t :: W := List.take_left
  rw [e0, e1, e2]
  simp

theorem split_at {B : List ℕ} {k : ℕ} (h0 : 0 < k) (hk : k < B.length) :
    ∃ a U t W, B = a :: (U ++ t :: W) ∧ U.length + 1 = k ∧ t = B[k] := by
  cases B with
  | nil => simp at hk
  | cons a B =>
    obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
    refine ⟨a, B.take k, B[k], B.drop (k + 1), ?_, by simp; omega, by simp⟩
    rw [List.cons_getElem_drop_succ, List.take_append_drop]

/-- The side of the first route on which slot m stands. -/
def sideOf (k m : ℕ) : Side := if m < k then .left else .right
def heightOf (k m : ℕ) : ℕ := if m < k then k - 1 - m else m - k - 1

theorem frame_lengths {B : List ℕ} {k : ℕ} (h0 : 0 < k) (hk : k < B.length) :
    (frameAt B 0 k).lengths = ⟨k - 1, B.length - k - 1⟩ := by
  obtain ⟨a, U, t, W, hB, hU, -⟩ := split_at h0 hk
  have hl : B.length = U.length + W.length + 2 := by rw [hB]; simp; omega
  rw [hl]
  subst hU
  rw [hB, frameAt_split]
  simp [SlotFrame.lengths]; omega

/-- The frames of two different targets, both different from slot 0. -/
theorem frame_fork {B : List ℕ} {k m : ℕ} (h0 : 0 < k) (hk : k < B.length) (hm0 : 0 < m)
    (hm : m < B.length) (hne : m ≠ k) :
    Fork (sideOf k m) (heightOf k m) (frameAt B 0 k) (frameAt B 0 m) := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨a, V, t, W, hB, hV, -⟩ := split_at h0 hk
    have hmV : m - 1 < V.length := by omega
    obtain ⟨b, hb⟩ : ∃ b, b = V[m - 1] := ⟨_, rfl⟩
    have hV' : V = V.take (m - 1) ++ b :: V.drop m := by
      rw [hb]
      conv_lhs => rw [← List.take_append_drop (m - 1) V]
      rw [show V.drop m = V.drop (m - 1 + 1) by congr 1; omega, List.cons_getElem_drop_succ]
    generalize V.take (m - 1) = X at hV'
    generalize hY : V.drop m = Y at hV'
    have hYl : Y.length = V.length - m := by rw [← hY]; simp
    have hXl : X.length + 1 = m := by
      have := congrArg List.length hV'
      simp only [List.length_append, List.length_cons] at this
      omega
    have e1 : frameAt B 0 k = ⟨t, a, V.reverse, W⟩ := by rw [hB, ← hV, frameAt_split]
    have e2 : frameAt B 0 m = ⟨b, a, X.reverse, Y ++ t :: W⟩ := by
      rw [hB, hV', ← hXl, List.append_assoc, List.cons_append, frameAt_split]
    have hh : heightOf k m = Y.length := by simp only [heightOf, ite_eq_left h]; omega
    have hs : sideOf k m = .left := by simp [sideOf, h]
    rw [e1, e2, hh, hs, hV']
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [SlotFrame.sideList]
    · simp [SlotFrame.sideList, List.drop_append]
    · simp [SlotFrame.sideList, F14.Side.other]
  · obtain ⟨a, U, t, W, hB, hU, -⟩ := split_at h0 hk
    have hl : B.length = U.length + W.length + 2 := by rw [hB]; simp; omega
    have hmW : m - k - 1 < W.length := by omega
    obtain ⟨b, hb⟩ : ∃ b, b = W[m - k - 1] := ⟨_, rfl⟩
    have hW' : W = W.take (m - k - 1) ++ b :: W.drop (m - k) := by
      rw [hb]
      conv_lhs => rw [← List.take_append_drop (m - k - 1) W]
      rw [show W.drop (m - k) = W.drop (m - k - 1 + 1) by congr 1; omega,
        List.cons_getElem_drop_succ]
    generalize hX : W.take (m - k - 1) = X at hW'
    generalize W.drop (m - k) = Y at hW'
    have hXl : X.length = m - k - 1 := by rw [← hX]; simp; omega
    have e1 : frameAt B 0 k = ⟨t, a, U.reverse, W⟩ := by rw [hB, ← hU, frameAt_split]
    have e2 : frameAt B 0 m = ⟨b, a, (U ++ t :: X).reverse, Y⟩ := by
      rw [hB, hW', show m = (U ++ t :: X).length + 1 by simp; omega,
        show a :: (U ++ t :: (X ++ b :: Y)) = a :: ((U ++ t :: X) ++ b :: Y) by simp,
        frameAt_split]
    have hh : heightOf k m = X.length := by
      simp only [heightOf, ite_eq_right (show ¬ m < k by omega)]; omega
    have hs : sideOf k m = .right := by simp [sideOf, show ¬ m < k by omega]
    rw [e1, e2, hh, hs, hW']
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [SlotFrame.sideList]
    · simp [SlotFrame.sideList, List.drop_append]
    · simp [SlotFrame.sideList, F14.Side.other]

section run
variable {k : ℕ} {x : FiniteSample k}

theorem sides_zero (c : FanCaller (ST1.representative x.1.1)) :
    P661.callerSides x c 0 = callerSplit x c := by
  simp [P661.callerSides]

theorem sides_succ (c : FanCaller (ST1.representative x.1.1)) {i : ℕ} {a}
    (h : (callerTrace x c)[i]? = some a) :
    P661.callerSides x c (i + 1) = a.after.frame.lengths := by
  obtain ⟨hi, ha⟩ := List.getElem?_eq_some_iff.1 h
  unfold P661.callerSides
  dsimp only
  rw [show min (i + 1) ((callerSplit x c :: (callerTrace x c).map (·.after.frame.lengths)).length - 1) =
    i + 1 by simp; omega]
  simp [h]
end run

/-- Lengths of the second route: shifted by a constant. -/
def Shift (s : Side) (h : ℕ) (a b : SideLengths) : Prop :=
  b.get s + (h + 1) = a.get s ∧ b.get s.other = a.get s.other + (h + 1)

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

/-- What is needed of a caller whose active slot is slot 0. -/
structure Ready (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (t : ℕ) : Prop where
  valid : CallerValid c
  located : Located c.disk
  source : c.sourceIndex = 0
  target : c.target x = some t

namespace Ready
variable {c : FanCaller (ST1.representative x.1.1)} {t : ℕ} (H : Ready x c t)
include H

theorem mem : t ∈ c.disk.boundary := H.valid.2.1 t (target_spec H.target).1

theorem index_lt : c.disk.boundary.idxOf t < c.disk.filling.1 := by
  rw [← boundary_length]; exact List.idxOf_lt_length_iff.2 H.mem

theorem index_pos : 0 < c.disk.boundary.idxOf t := by
  rcases Nat.eq_zero_or_pos (c.disk.boundary.idxOf t) with h | h
  · exfalso
    apply (target_spec H.target).2
    have h1 := List.getElem?_idxOf H.mem
    rw [h] at h1
    simp [FanCaller.active, H.source, h1]
  · exact h

theorem split : callerSplit x c = ⟨c.disk.boundary.idxOf t - 1,
    c.disk.filling.1 - c.disk.boundary.idxOf t - 1⟩ := by
  unfold callerSplit
  rw [H.source, H.target, Option.getD_some, frame_lengths H.index_pos
    (by rw [boundary_length]; exact H.index_lt), boundary_length]

theorem trace : callerTrace x c = peelTrace x (6 * (k + 1) + 1)
    ⟨c.disk, frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)⟩ := by
  simp only [callerTrace, H.target, routeTrace, H.source]

theorem initial : (PeelState.mk c.disk (frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t))).Valid := by
  have := caller_initial H.valid H.target
  rwa [H.source] at this

theorem card : Fintype.card (DiskDart c.disk.filling.2) < 6 * (k + 1) + 1 := by
  have hh := Fintype.card_le_of_injective c.disk.dart H.valid.1
  rw [P70.tutteSide_card] at hh
  exact Nat.lt_succ_of_le hh
end Ready

/-- **Two callers in related disks**, both from slot 0, with targets at the slots i and m: the
side lengths differ by a constant as long as the first route keeps the side of m high. -/
theorem runs_agree (S : Across x y) {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative y.1.1)} {t t' : ℕ} (hc : Ready x c t) (hd : Ready y d t')
    (hD : DiskRel S.rel c.disk d.disk) {i m : ℕ} (hi : c.disk.boundary.idxOf t = i)
    (hm : d.disk.boundary.idxOf t' = m) (hne : m ≠ i) {N : ℕ} (hN : N ≤ (callerTrace x c).length)
    (hh : ∀ n ≤ N, heightOf i m < (P661.callerSides x c n).get (sideOf i m)) :
    N ≤ (callerTrace y d).length ∧ ∀ n ≤ N,
      Shift (sideOf i m) (heightOf i m) (P661.callerSides x c n) (P661.callerSides y d n) := by
  subst hi hm
  have hb := hD.boundary S.number
  have hlen : d.disk.boundary.length = c.disk.boundary.length := by rw [hb, List.length_map]
  have hi1 := hc.index_lt; have hi0 := hc.index_pos
  have hm1 := hd.index_lt; have hm0 := hd.index_pos
  rw [← boundary_length] at hi1
  rw [← boundary_length, hlen] at hm1
  have F := frame_fork hi0 hi1 hm0 hm1 hne
  have hS : StateRel S ⟨c.disk, frameAt c.disk.boundary 0 (d.disk.boundary.idxOf t')⟩
      ⟨d.disk, frameAt d.disk.boundary 0 (d.disk.boundary.idxOf t')⟩ := by
    refine ⟨hD, ?_⟩
    dsimp only
    generalize d.disk.boundary.idxOf t' = m
    rw [hb, frameAt_map (by omega)]
  have key := trace_fork S (6 * (k + 1) + 1) (6 * (l + 1) + 1) _
    (frameAt c.disk.boundary 0 (d.disk.boundary.idxOf t')) _
    hc.initial hd.initial hc.located hd.located F hS hd.card N
    (fun n hn a ha => by
      have := hh (n + 1) hn
      rw [sides_succ c (hc.trace ▸ ha), lengths_side] at this
      exact this)
  rw [← hc.trace, ← hd.trace] at key
  have hstep (n : ℕ) (hn : n < N) : ∃ a a', (callerTrace x c)[n]? = some a ∧
      (callerTrace y d)[n]? = some a' ∧ Shifted
        (sideOf (c.disk.boundary.idxOf t) (d.disk.boundary.idxOf t'))
        (heightOf (c.disk.boundary.idxOf t) (d.disk.boundary.idxOf t')) a a' := by
    obtain ⟨a', h1, h2⟩ := key n hn _ (List.getElem?_eq_getElem (by omega))
    exact ⟨_, a', List.getElem?_eq_getElem (by omega), h1, h2⟩
  constructor
  · rcases Nat.eq_zero_or_pos N with rfl | h
    · exact Nat.zero_le _
    · obtain ⟨-, a', -, h1, -⟩ := hstep (N - 1) (by omega)
      have := (List.getElem?_eq_some_iff.1 h1).1
      omega
  · intro n hn
    cases n with
    | zero =>
      rw [sides_zero, sides_zero, hc.split, hd.split, ← boundary_length, ← boundary_length, hlen]
      have e1 := F.near_length; have e2 := F.far_length
      simp only [← lengths_side] at e1 e2
      rw [frame_lengths hi0 hi1, frame_lengths hm0 hm1] at e1 e2
      exact ⟨e1, e2⟩
    | succ n =>
      obtain ⟨a, a', h1, h2, h3⟩ := hstep n hn
      rw [sides_succ c h1, sides_succ d h2]
      exact h3.2

/-- The same slot as target: the two routes have equal lengths. -/
theorem runs_equal (S : Across x y) {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative y.1.1)} {t t' : ℕ} (hc : Ready x c t) (hd : Ready y d t')
    (hD : DiskRel S.rel c.disk d.disk) (hi : d.disk.boundary.idxOf t' = c.disk.boundary.idxOf t) :
    (callerTrace y d).length = (callerTrace x c).length ∧
      ∀ n, P661.callerSides y d n = P661.callerSides x c n := by
  have hb := hD.boundary S.number
  have hlen : d.disk.boundary.length = c.disk.boundary.length := by rw [hb, List.length_map]
  have hi1 := hc.index_lt
  rw [← boundary_length] at hi1
  have hS : StateRel S ⟨c.disk, frameAt c.disk.boundary 0 (c.disk.boundary.idxOf t)⟩
      ⟨d.disk, frameAt d.disk.boundary 0 (d.disk.boundary.idxOf t')⟩ := by
    refine ⟨hD, ?_⟩
    dsimp only
    rw [hi, hb, frameAt_map (by omega)]
  have key := traces_related S _ _ _ _ hc.initial hd.initial hc.located hd.located hS
    (c.disk.blue ^^ d.disk.blue) (by cases c.disk.blue <;> cases d.disk.blue <;> rfl) hc.card hd.card
  rw [← hc.trace, ← hd.trace] at key
  have h0 : callerSplit y d = callerSplit x c := by
    rw [hc.split, hd.split, hi, ← boundary_length, ← boundary_length, hlen]
  have h1 : (callerTrace y d).map (·.after.frame.lengths) =
      (callerTrace x c).map (·.after.frame.lengths) := by
    refine (List.forall₂_iff_get.1 (?_ : List.Forall₂ (· = ·) _ _) |> fun h =>
      List.ext_get h.1 fun n a b => h.2 n a b)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.Forall₂.flip (key.imp fun a a' h => ?_)
    show a'.after.frame.lengths = a.after.frame.lengths
    rw [h.2.2.1.2]; exact frameMap_lengths _ _
  refine ⟨key.length_eq.symm, fun n => ?_⟩
  unfold P661.callerSides
  rw [h0, h1]

end CriticalFK.P1291
