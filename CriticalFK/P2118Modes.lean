import CriticalFK.P1404Stable
import CriticalFK.P1616Children
import CriticalFK.P661Root

/-! P2118: the mode of every caller above a request does not change with the private seeds. The direction of the child of a face step is
the side of the step, also for a point disk, and the step itself is unchanged. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2118
open I01 S03 P1404 P873 P872 P865

section one
variable {k : ℕ} {y : FiniteSample k} {v : Seeds}

theorem mode_sign (y : FiniteSample k) (c : FanCaller (ST1.representative y.1.1)) :
    (callerMode y c).2.1 = (c.positive, callerDirection y c) := by
  unfold callerMode
  split_ifs <;> rfl

/-- The side of a face step is the direction bit of its child, also if the child is a point disk. -/
theorem side_dir {z : PeelState (ST1.representative y.1.1)} {e : PeelEvent (ST1.representative y.1.1)} (hz : P659.Located z.disk)
    (he : IsPeelEvent y z e) {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) :
    s = if physicalDirection y e.child.outerFlag then .right else .left := by
  rcases Nat.eq_zero_or_pos e.child.filling.1 with h | h
  · rw [P1616.outer_zero h]; exact (P1616.face_anchor hz he hs h).2
  · exact P659.event_face_direction hz he hs h

theorem dir_same {z z' : PeelState (ST1.representative y.1.1)} {e : PeelEvent (ST1.representative y.1.1)} (hz : P659.Located z.disk)
    (he : IsPeelEvent y z e) (hz' : P659.Located z'.disk) (he' : IsPeelEvent (k := k) (y.1, v) z' e) {s : F14.Side} {runs : List ℕ}
    (hs : e.step = .face s runs) : physicalDirection (k := k) (y.1, v) e.child.outerFlag = physicalDirection y e.child.outerFlag := by
  have h1 := side_dir hz he hs
  have h2 : s = if physicalDirection (k := k) (y.1, v) e.child.outerFlag then .right else .left := side_dir (y := (y.1, v)) hz' he' hs
  rw [h1] at h2
  revert h2
  cases physicalDirection y e.child.outerFlag <;> cases physicalDirection (k := k) (y.1, v) e.child.outerFlag <;> simp

theorem targetAt_same {d : FanCaller (ST1.representative y.1.1)} (h : ∀ j, targetSeed v d.poolKey j = targetSeed y.2 d.poolKey j) :
    d.targetAt (k := k) (y.1, v) = d.targetAt y := by
  funext j
  change (cyclicSlot d.originalRim.length (targetSeed v d.poolKey j)).bind _ = _
  rw [h]; rfl

/-- A caller which carries inherited labels. -/
theorem mode_inherit {d : FanCaller (ST1.representative y.1.1)} (hf : d.fresh = false) (hp : d.positive = false)
    (h : ∀ j, targetSeed v d.poolKey j = targetSeed y.2 d.poolKey j) : callerMode (k := k) (y.1, v) d = callerMode y d := by
  have ht := targetAt_same h
  simp only [callerMode, hf, Bool.false_eq_true, ite_false, callerNode, callerDirection, hp, Bool.false_and, ht]

theorem mode_fresh (D : EmbeddedDisk (ST1.representative y.1.1)) (b : Bool)
    (h : b = true → physicalDirection (k := k) (y.1, v) D.outerFlag = physicalDirection y D.outerFlag) :
    callerMode (k := k) (y.1, v) (freshCaller (k := k) (y.1, v) D b) = callerMode y (freshCaller y D b) := by
  rw [callerMode_fresh _ _ rfl, callerMode_fresh _ _ rfl]
  cases b with
  | false => rfl
  | true =>
    have : callerDirection (k := k) (y.1, v) (freshCaller (k := k) (y.1, v) D true) = callerDirection y (freshCaller y D true) := by
      change (true && _) = (true && _)
      rw [Bool.true_and, Bool.true_and]; exact h rfl
    rw [this]; rfl

/-- **A child has the same mode.** -/
theorem mode_child {c : FanCaller (ST1.representative y.1.1)} {e : PeelEvent (ST1.representative y.1.1)}
    (hd : ∀ s runs, e.step = .face s runs → physicalDirection (k := k) (y.1, v) e.child.outerFlag = physicalDirection y e.child.outerFlag)
    (h : ∀ j, targetSeed v c.poolKey j = targetSeed y.2 c.poolKey j) :
    callerMode (k := k) (y.1, v) (detachedCaller (k := k) (y.1, v) c e) = callerMode y (detachedCaller y c e) := by
  obtain ⟨st, si, ch, af⟩ := e
  cases st with
  | face s runs => exact mode_fresh ch true fun _ => hd s runs rfl
  | bridge s j =>
    by_cases h1 : c.eligible.filter (· ∈ ch.boundary) = []
    · have a1 : detachedCaller (k := k) (y.1, v) c ⟨.bridge s j, si, ch, af⟩ = freshCaller (k := k) (y.1, v) ch false := ite_eq_left h1
      have a2 : detachedCaller y c ⟨.bridge s j, si, ch, af⟩ = freshCaller y ch false := ite_eq_left h1
      rw [a1, a2]
      exact mode_fresh ch false (fun h => by cases h)
    · have a1 : detachedCaller (k := k) (y.1, v) c ⟨.bridge s j, si, ch, af⟩ =
        ⟨ch, c.poolKey, c.originalRim, c.eligible.filter (· ∈ ch.boundary), 0, false, false⟩ := ite_eq_right h1
      have a2 : detachedCaller y c ⟨.bridge s j, si, ch, af⟩ =
        ⟨ch, c.poolKey, c.originalRim, c.eligible.filter (· ∈ ch.boundary), 0, false, false⟩ := ite_eq_right h1
      rw [a1, a2]
      exact mode_inherit rfl rfl h

end one

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem event_at {n : S12.Address} {c} (hb : x.2.2.2 = false) (hc : mosaicCaller x n = some c) {l : ℕ} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    (he : (mosaicTrace x n)[l]? = some e) : ∃ z, P659.Located z.disk ∧ IsPeelEvent x.2.1 z e := by
  rw [P874.requestTrace_eq hc] at he
  unfold callerTrace at he
  split at he
  · simp at he
  · exact P659.trace_event_located _ (P1291.mosaic_good hb hc).2 (List.mem_of_getElem? he)

/-- The outer flags of the two root disks lie on the marked loop. -/
theorem root_loop {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    P661.OnLoop (markedLoop x) pair.1.outerFlag ∧ P661.OnLoop (markedLoop x) pair.2.outerFlag := by
  have h := hp
  unfold embeddedCut at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨q, -, h⟩ := h
  split_ifs at h with hex
  have hR := hex.choose_spec
  have hp' := Option.some.inj h
  constructor
  · rw [← hp']
    unfold EmbeddedDisk.outerFlag
    split
    · rfl
    · rename_i a ha
      obtain ⟨i, hi⟩ := P661.blue_base q.1 q.2.1 q.2.2 ha
      have hb := P661.base_loop hR hi
      split
      · rename_i t ht
        have ht' : hex.choose.symm (Sum.inl (Sum.inl a)) = Sum.inl t := ht
        rw [ht'] at hb
        exact hb
      · rename_i t ht
        have ht' : hex.choose.symm (Sum.inl (Sum.inl a)) = Sum.inr t := ht
        rw [ht'] at hb
        exact hb
  · rw [← hp']
    unfold EmbeddedDisk.outerFlag
    split
    · rfl
    · rename_i a ha
      obtain ⟨i, hi⟩ := P661.red_base q.1 q.2.1 q.2.2 ha
      have hb := P661.base_loop hR hi
      split
      · rename_i t ht
        have ht' : hex.choose.symm (Sum.inl (Sum.inr a)) = Sum.inl t := ht
        rw [ht'] at hb
        exact hb
      · rename_i t ht
        have ht' : hex.choose.symm (Sum.inl (Sum.inr a)) = Sum.inr t := ht
        rw [ht'] at hb
        exact hb

/-- The marked flag is a dart of the ring, so it lies in none of the two root disks. -/
theorem root_out {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    Sum.inl x.2.2 ∉ range pair.1.dart ∧ Sum.inl x.2.2 ∉ range pair.2.dart := by
  have h := hp
  unfold embeddedCut at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨q, -, h⟩ := h
  split_ifs at h with hex
  obtain ⟨-, -, -, i, -, hi⟩ := hex.choose_spec
  have hp' := Option.some.inj h
  constructor
  · rw [← hp']
    rintro ⟨a, ha⟩
    have ha : hex.choose.symm (.inl (.inl a)) = .inl x.2.2 := ha
    rw [Equiv.symm_apply_eq] at ha
    have := ha.trans hi
    cases this
  · rw [← hp']
    rintro ⟨a, ha⟩
    have ha : hex.choose.symm (.inl (.inr a)) = .inl x.2.2 := ha
    rw [Equiv.symm_apply_eq] at ha
    have := ha.trans hi
    cases this

/-- The marked flag lies in no retained disk. -/
theorem kept_root (A : Alive x P q m) {i D} (hD : Kept x P q m i D) : Sum.inl x.2.2 ∉ range D.dart := by
  intro h
  obtain ⟨r, hi, hr, hs⟩ := hD.sub A
  obtain ⟨c, hc⟩ := caller_of (A.valid i r hi) hr.1
  have key : ∀ n : S12.Address, Under n r.address → (n = [] ∨ n = [0]) → False := by
    intro n hn h0
    obtain ⟨d, hd, hsub⟩ := under_some hn hc
    have h1 := hsub (hs h)
    rw [nameDarts_eq hd] at h1
    rcases h0 with rfl | rfl <;> obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hd <;> cases Option.some.inj h
    · exact (root_out hp).1 h1
    · exact (root_out hp).2 h1
  have base : ∀ n : S12.Address, Under [] n ∨ Under [0] n := by
    intro n
    induction hL : n.length using Nat.strong_induction_on generalizing n with
    | _ L ih =>
    rcases P1311.address_cases n with rfl | rfl | ⟨b, s, rfl⟩
    · exact .inl .refl
    · exact .inr .refl
    · exact (ih b.length (by rw [← hL, child_length]; omega) b rfl).imp (fun h => h.tail ⟨s, rfl⟩) fun h => h.tail ⟨s, rfl⟩
  rcases base r.address with h1 | h1
  · exact key _ h1 (.inl rfl)
  · exact key _ h1 (.inr rfl)

section two
variable {u : Seeds} (A : Alive x P q m) (H : Hidden x P q m u)
  (hr0 : physicalDirection (P1302.setTape x u).2.1 x.2.2 = physicalDirection x.2.1 x.2.2)
include A H

/-- The labels of a needed caller are read from unchanged seeds. -/
theorem pool_need {n : S12.Address} {l i r c} (hN : Needs x P q m n l i r) (hc : mosaicCaller x n = some c) (j : ℕ) :
    targetSeed u c.poolKey j = targetSeed x.2.1.2 c.poolKey j := by
  obtain ⟨b, d, hb, hd, hk, -⟩ := pool_origin n hc
  rw [← hk]
  by_cases hbn : b = n
  · subst hbn; exact H.slot hN hd 2 (.inr rfl) j
  · obtain ⟨l', hN'⟩ := needs_up A hN.1 hN.2.1 hb hN.occurs.1 hbn
    exact H.slot hN' hd 2 (.inr rfl) j

theorem child_mode {n : S12.Address} {l i r c} {e : PeelEvent (ST1.representative x.2.1.1.1)} (hN : Needs x P q m n l i r)
    (hc : mosaicCaller x n = some c) {l' : ℕ} (hl : l' ≤ l) (he : (mosaicTrace x n)[l']? = some e) :
    callerMode (P1302.setTape x u).2.1 (detachedCaller (P1302.setTape x u).2.1 c e) = callerMode x.2.1 (detachedCaller x.2.1 c e) := by
  refine mode_child (y := x.2.1) (v := u) (fun s runs hs => ?_) (pool_need A H hN hc)
  obtain ⟨z, hz, hz'⟩ := event_at H.bit hc he
  have hc' := (caller_agree A H n hN).trans hc
  obtain ⟨w, hw, hw'⟩ := event_at (x := P1302.setTape x u) H.bit hc' ((event_need A H hN hl).trans he)
  exact dir_same hz hz' hw hw' hs

include hr0

/-- **Every caller at or above a request has the same mode.** -/
theorem caller_mode {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : Plain r) {n : S12.Address} (hn : Under n r.address) {c}
    (hc : mosaicCaller x n = some c) : ∃ c', mosaicCaller (P1302.setTape x u) n = some c' ∧ Twin x u c c' ∧
      callerMode (P1302.setTape x u).2.1 c' = callerMode x.2.1 c := by
  obtain ⟨c', hc', T⟩ := twin_of A H hi hr hn hc
  refine ⟨c', hc', T, ?_⟩
  rcases P1311.address_cases n with rfl | rfl | ⟨b, s, rfl⟩
  · obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨pair', hp', h'⟩ := Option.bind_eq_some_iff.mp hc'
    obtain rfl : pair' = pair := Option.some.inj (hp'.symm.trans hp)
    cases Option.some.inj h
    cases Option.some.inj h'
    have h0 := (root_loop hp).1
    exact mode_fresh (y := x.2.1) (v := u) pair'.1 true fun _ => (P661.direction_of_loop (P1302.setTape x u) h0).trans
      (hr0.trans (P661.direction_of_loop x h0).symm)
  · obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨pair', hp', h'⟩ := Option.bind_eq_some_iff.mp hc'
    obtain rfl : pair' = pair := Option.some.inj (hp'.symm.trans hp)
    cases Option.some.inj h
    cases Option.some.inj h'
    have h0 := (root_loop hp).2
    exact mode_fresh (y := x.2.1) (v := u) pair'.2 true fun _ => (P661.direction_of_loop (P1302.setTape x u) h0).trans
      (hr0.trans (P661.direction_of_loop x h0).symm)
  · obtain ⟨c0, f, κ, ρ, l', e, hc0, h0, hκ, hj, he, hde⟩ := child_read hc
    have hN := needs_child (P := P) (m := m) hi hr hn hc he (by rw [hde, P505.detachedCaller_disk])
    have hc0' := (caller_agree A H b hN).trans hc0
    have h1 := child_agree A H hN hc0 hc0' h0 hκ hj he
    obtain rfl := Option.some.inj (hc'.symm.trans h1)
    rw [hde]
    exact child_mode A H hN hc0 le_rfl he

end two
end CriticalFK.P2118
