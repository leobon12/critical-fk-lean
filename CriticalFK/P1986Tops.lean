import CriticalFK.P1986Main
import CriticalFK.P1647Tops

/-! P1986. Whether the active slot at one cut is old at another cut settles. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1649 (Alive Settles On IsA Bd)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut low sideLen Fixed)
open P1647 (OldTop)
open P865 (isRing)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address}

/-- The active slot is not old if the other cut is not earlier. -/
theorem old_late (H : Alive x a) {t u : MosaicTime} {σ : F14.Side} (h : stp c P m x a u ≤ stp c P m x a t) : ¬ OldTop x P c.key.requests m a t u σ := by
  rintro ⟨z, w, hz, hw, hg⟩
  have hz : mosaicState x a (stp c P m x a t) = some z := hz
  have hw : mosaicState x a (stp c P m x a u) = some w := hw
  have h1 : On x a (stp c P m x a t) σ (w.frame.sideList σ).length w.frame.active := ⟨z, hz, hg⟩
  rcases h.eq_or_lt with h2 | h2
  · rw [← h2] at h1
    exact h1.not_a H ⟨w, hw, rfl⟩
  · exact P1649.IsA.gone H h2 ⟨w, hw, rfl⟩ (h1.bd H)

/-- An old active slot is below all lengths up to a time before the cut. -/
theorem old_low (H : Alive x a) {t u : MosaicTime} {σ : F14.Side} {k : ℕ} (hk : k + 1 = stp c P m x a u) (htk : stp c P m x a t ≤ k)
    (h : OldTop x P c.key.requests m a t u σ) : sideLen x a (stp c P m x a u) σ < low x a (stp c P m x a t) k σ := by
  obtain ⟨⟨d, hd⟩, h0⟩ := H
  obtain ⟨z, w, hz, hw, hg⟩ := h
  have hw : mosaicState x a (stp c P m x a u) = some w := hw
  rw [P1649.sideLen_eq hw]
  exact P1647.top_low hd h0 htk hz (by rw [hk]; exact hw) hg

theorem state_ex (H : Alive x a) {k : ℕ} (hk : k ≤ (mosaicTrace x a).length) : ∃ z, mosaicState x a k = some z := by
  obtain ⟨⟨d, hd⟩, h0⟩ := H
  rcases k with _ | k
  · exact ⟨_, P874.requestState_zero hd⟩
  · obtain ⟨-, -, -, -, -, h⟩ := P872.step_data hd (List.getElem?_eq_getElem (show k < (mosaicTrace x a).length by omega))
    exact ⟨_, h⟩

/-- **The active slot after a designated bridge.** -/
theorem old_bridge (h : Draft c P m x) (H : Alive x a) {i r} (hr : (requests c)[i]? = some r) (ha : r.address = a) (hj : r.isJump = true) {z e τ k}
    (he : P965.jumpAt x P c.key.requests m a i z e) (hs : e.step = .bridge τ k) {t} {σ : F14.Side} (ht : stp c P m x a t ≤ stp c P m x a (.beforeJump i)) :
    OldTop x P c.key.requests m a t (.afterJump i) σ ↔
      sideLen x a (stp c P m x a (.afterJump i)) σ < low x a (stp c P m x a t) (stp c P m x a (.beforeJump i)) σ := by
  have h1 : stp c P m x a (.beforeJump i) + 1 = stp c P m x a (.afterJump i) := by
    subst ha; obtain ⟨g1, g2, -⟩ := jump_stp h hr hj; rw [g1, g2]
  refine ⟨old_low H h1 ht, fun hl => ?_⟩
  have h2 := (move_lt h (Move.jump hr ha hj)).2
  obtain ⟨z1, hz1⟩ := state_ex H (k := stp c P m x a t) (by omega)
  obtain ⟨w, hw⟩ := state_ex H h2
  have h3 := side_step he.2 σ
  have h3 : (sideLen x a (stp c P m x a (.beforeJump i) + 1) σ : ℤ) = sideLen x a (stp c P m x a (.beforeJump i)) σ + if e.step.side = σ then e.step.increment else 0 := h3
  rw [h1] at h3
  have h4 : low x a (stp c P m x a t) (stp c P m x a (.beforeJump i)) σ ≤ sideLen x a (stp c P m x a (.beforeJump i)) σ := P1649.low_le ht le_rfl σ
  have hz : mosaicState x a (stp c P m x a (.beforeJump i)) = some z := he.1
  have h5 : sideLen x a (stp c P m x a (.afterJump i)) σ + 2 ≤ sideLen x a (stp c P m x a (.beforeJump i)) σ := by
    rw [hs] at h3
    simp only [F14.Step.increment] at h3
    split_ifs at h3 <;> omega
  obtain ⟨⟨d, hd⟩, h0⟩ := H
  rw [P1649.sideLen_eq hw] at hl h5
  rw [P1649.sideLen_eq hz] at h5
  exact ⟨z1, w, hz1, hw, P1647.low_top hd h0 ht hz1 hz (by rw [h1]; exact hw) hl h5⟩

variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales}

theorem tops_all (H : Run c Q M X s) (hr : readsTarget c a) {t u : MosaicTime} (σ : F14.Side) (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) :
    Fixed fun j => OldTop (X j) (Q j) c.key.requests (M j) a t u σ := by
  have ha := reads_mem hr
  have hal := fun j => reads_alive (H.draft j) hr
  rcases le_or_gt (stp c (Q 0) (M 0) (X 0) a u) (stp c (Q 0) (M 0) (X 0) a t) with h0 | h0
  · exact (Settles.of_not (.of_forall fun j => old_late (hal j) ((H.le_iff ha hu ht 0 j).1 h0))).fixed
  obtain ⟨i, l, u', hm, hu'⟩ := cut_prev (H.draft 0) hu (by omega)
  have hsame : ∀ j, stp c (Q j) (M j) (X j) a u' = stp c (Q j) (M j) (X j) a u := fun j => (H.eq_iff ha hm.cuts.2 hu 0 j).1 hu'
  have htl0 : stp c (Q 0) (M 0) (X 0) a t ≤ stp c (Q 0) (M 0) (X 0) a l := (cut_out (H.draft 0) hm ht).resolve_right (by omega)
  have htl := fun j => (H.le_iff ha ht hm.cuts.1 0 j).1 htl0
  have hA := outside_ins (P := Q 0) (m := M 0) (c := c) (X 0) a
  have hold : ∀ j, OldTop (X j) (Q j) c.key.requests (M j) a t u σ ↔ OldTop (X j) (Q j) c.key.requests (M j) a t u' σ := fun j => by
    have h1 : requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) a u' = requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) a u := hsame j
    unfold OldTop; rw [h1]
  suffices h : Settles fun j => OldTop (X j) (Q j) c.key.requests (M j) a t u' σ from (h.congr (.of_forall hold)).fixed
  have hlow := low_cb (E := ∅) H ha hA σ ht _ l hm.cuts.1 htl0 rfl
  have hside := side_cb (E := ∅) H ha hA σ _ u' hm.cuts.2 rfl
  cases hm with
  | sweep hi =>
    refine .of_not ?_
    -- the end of a sweep is far above its least value
    have hlt : sweepRank (requests c) i < c.key.schema.sweeps :=
      (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ hi rfl)).1
    let e : Ix c := .inr (⟨_, hlt⟩, ix σ)
    have h1 : Comb (RR c Q M X (I0 c Q M X a)) {e} fun j => (sideLen (X j) a (stp c (Q j) (M j) (X j) a u') σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a l) σ := by
      have e1 : ∀ j, mosaicFirstValue (X j) (Q j) c.key.requests (M j) (if σ = .left then .sweepLeft (sweepRank (requests c) i) else .sweepRight (sweepRank (requests c) i)) =
          (sideLen (X j) a (stp c (Q j) (M j) (X j) a u') σ : ℤ) - sideLen (X j) a (stp c (Q j) (M j) (X j) a l) σ := fun j => by
        have h1 : ∀ l, (sideLen (X j) a l σ : ℤ) = (((mosaicState (X j) a l).map fun z => z.frame.lengths).getD (⟨0, 0⟩ : S08.SideLengths)).get σ := fun l => by
          unfold sideLen
          cases mosaicState (X j) a l <;> cases σ <;> rfl
        rw [h1, h1]
        cases σ <;> simp only [reduceCtorEq, ite_true, ite_false, mosaicFirstValue, P865.sweep_value hi rfl] <;> rfl
      obtain ⟨q, hq⟩ := P1960.keyForm_one (c := c) (K := if σ = .left then .sweepLeft (sweepRank (requests c) i) else .sweepRight (sweepRank (requests c) i))
        (P881.key_mem hi (by cases σ <;> simp [requestCoordinates]) (by cases σ <;> simp))
      refine (Comb.base (i := (.inl q : Ix c)) (by simp [e])).congr (.of_forall fun j => ?_)
      rw [← e1 j]
      have h2 : corr c (Q j) (M j) (X j) (I0 c Q M X a) (if σ = .left then .sweepLeft (sweepRank (requests c) i) else .sweepRight (sweepRank (requests c) i)) = 0 := by
        cases σ <;> simp [corr]
      simp only [RR, rawOf, show c.key.schema.first[q] = _ from hq, h2, add_zero, chartCoordinates]
      cases σ <;> rfl
    have h2 : Comb (RR c Q M X (I0 c Q M X a)) {e} fun j => ((sideLen (X j) a (stp c (Q j) (M j) (X j) a u') σ : ℤ) -
        low (X j) a (stp c (Q j) (M j) (X j) a l) (stp c (Q j) (M j) (X j) a u') σ) - (-1) * RR c Q M X (I0 c Q M X a) e j :=
      h1.congr (.of_forall fun j => by
        rw [low_sweep (H.draft j) hi σ]
        change _ - (-1) * wl (keyWord c (keyOf c (Q j) (M j) (X j)) (sweepRank (requests c) i)) (ix σ) = _
        ring)
    have hlt' := fun j => move_lt (H.draft j) (Move.sweep (c := c) hi)
    obtain ⟨κ, h3, h4⟩ := Comb.not_fixed (H.free _) (mem_singleton e) (by norm_num) h2
    have h5 := to_top H.scale h3 h4 (.of_forall fun j => sub_nonneg.2 (by exact_mod_cast P1649.low_le (hlt' j).1.le le_rfl σ))
    refine (h5.eventually_gt_atTop 0).mono fun j hj hold => ?_
    obtain ⟨k, hk⟩ : ∃ k, k + 1 = stp c (Q j) (M j) (X j) a u' := ⟨_, Nat.succ_pred_eq_of_pos (by have := (hlt' j).1; omega)⟩
    have h6 := old_low (hal j) hk (by have := (hlt' j).1; have := htl j; omega) hold
    obtain ⟨p, h7, h8, h9⟩ : ∃ p, stp c (Q j) (M j) (X j) a l ≤ p ∧ p ≤ stp c (Q j) (M j) (X j) a u' ∧
        low (X j) a (stp c (Q j) (M j) (X j) a l) (stp c (Q j) (M j) (X j) a u') σ = sideLen (X j) a p σ :=
      Nat.sInf_mem (s := {k | ∃ i, stp c (Q j) (M j) (X j) a l ≤ i ∧ i ≤ stp c (Q j) (M j) (X j) a u' ∧ k = sideLen (X j) a i σ}) ⟨_, _, le_rfl, (hlt' j).1.le, rfl⟩
    rcases h8.eq_or_lt with h10 | h10
    · rw [h9, h10] at hj; omega
    · have := P1649.low_le (x := X j) (n := a) (show stp c (Q j) (M j) (X j) a t ≤ p from (htl j).trans h7) (show p ≤ k by omega) σ
      omega
  | @jump r hr' hra hj =>
    have hs := fun j => jump_see (H.draft j) hr' hj
    choose z e h1 h2 h3 using hs
    rw [hra] at h1
    cases hup : P1923.isUp r with
    | false =>
      have h4 : ∀ j, ∃ σ k, (e j).step = .bridge σ k := fun j => by have := h3 j; rwa [hup, ite_eq_right (by simp)] at this
      refine (Comb.lt (H.free _) hside hlow).congr (.of_forall fun j => ?_)
      obtain ⟨τ, k, h4⟩ := h4 j
      rw [old_bridge (H.draft j) (hal j) hr' hra hj (h1 j) h4 (htl j)]
      omega
    | true =>
      have h4 : ∀ j, ∃ σ runs, (e j).step = .face σ runs := fun j => by have := h3 j; rwa [hup, ite_eq_left rfl] at this
      choose τ runs h4 using h4
      refine .of_not ?_
      have hring := ring_up hj hup
      have h5 : Big Q fun j => ((runs j).length : ℤ) := by
        refine (Big.sum ⟨i, self_ring hr' hring⟩ (S := ringSet c (Q 0) (M 0) (X 0) r.address i) (f := fun i' j => P865.outerAt (X j) (Q j) (M j) (requests c) i') fun i' hi' => ?_).congr fun j => ?_
        · obtain ⟨r', g1, g2, -⟩ := ringSet_mem hi'
          exact outer_big H g1 (P865.chunk_of_ring g2)
        · rw [H.ringSet_eq hr' hj 0 j, (ring_two (H.draft j) hr' hj hring (hra ▸ h1 j) (h4 j)).1]
      obtain ⟨κ, h6, h7⟩ := h5
      refine ((to_top H.scale h6.ne' h7 (.of_forall fun j => by positivity)).eventually_ge_atTop 2).mono fun j hj2 hold => ?_
      have h8 : stp c (Q j) (M j) (X j) a (.beforeJump i) + 1 = stp c (Q j) (M j) (X j) a (.afterJump i) := by
        subst hra; obtain ⟨g1, g2, -⟩ := jump_stp (H.draft j) hr' hj; rw [g1, g2]
      have h9 := old_low (hal j) h8 (htl j) hold
      have h10 := P1649.low_le (x := X j) (n := a) (htl j) le_rfl σ
      have h11 := side_step (h1 j).2 σ
      have h11 : (sideLen (X j) a (stp c (Q j) (M j) (X j) a (.beforeJump i) + 1) σ : ℤ) = sideLen (X j) a (stp c (Q j) (M j) (X j) a (.beforeJump i)) σ +
        if (e j).step.side = σ then (e j).step.increment else 0 := h11
      rw [h8, h4 j] at h11
      simp only [F14.Step.increment] at h11
      split_ifs at h11 <;> omega

end CriticalFK.P1986
