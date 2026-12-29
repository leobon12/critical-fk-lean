import CriticalFK.P1230Board

/-! P1230: the finite board at an old slot which a step swallows. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1230
open I01 S03 S08 S48 P490 P656 P657 P799 P909

variable {x : FanInput} {J : JoinedDisk x.1.1 x.1.2} {w : Window} {t : ℕ}

theorem keeps_at (h : Ready x J w t) {a : F14.Side} {m u : ℕ} (hm : m < (start J w).get a) (hu : ((rootFrame J w t).sideList a)[m]? = some u)
    {i : ℕ} {ev} (hev : (callerTrace (seeded J x.2) (root J w))[i]? = some ev) :
    Keeps (seeded J x.2) (root J w) ev u ↔ ∃ j d, ev.step = .bridge a j ∧
      runLengths (callerSplit (seeded J x.2) (root J w)) ((callerSteps (seeded J x.2) (root J w)).take i) = some d ∧
      d.get a - j ≤ m ∧ m < (kept (callerSplit (seeded J x.2) (root J w)) (start J w) (callerSteps (seeded J x.2) (root J w)) i).get a := by
  have h1 : OldBoundary (root J w).eligible (root J w).disk := oldBoundary_of_subset root_valid.1 root_valid.2.1
  have h2 : (rootFrame J w t).Valid := (caller_initial root_valid h.target).2.1
  have h3 := h.prefix
  exact keeps_iff (x := seeded J x.2) (root J w) h.target h1 h2 h3 hev hu hm

theorem step_at {i : ℕ} {ev} (hev : (callerTrace (seeded J x.2) (root J w))[i]? = some ev) :
    (callerSteps (seeded J x.2) (root J w))[i]? = some ev.step := by
  unfold callerSteps; rw [List.getElem?_map, hev]; rfl

/-- Two steps which keep the same slot are equal. -/
theorem keeps_unique (h : Ready x J w t) {a : F14.Side} {m u : ℕ} (hm : m < (start J w).get a) (hu : ((rootFrame J w t).sideList a)[m]? = some u)
    {i i' : ℕ} {ev ev'} (hev : (callerTrace (seeded J x.2) (root J w))[i]? = some ev) (hev' : (callerTrace (seeded J x.2) (root J w))[i']? = some ev')
    (hK : Keeps (seeded J x.2) (root J w) ev u) (hK' : Keeps (seeded J x.2) (root J w) ev' u) : i' = i := by
  obtain ⟨l, d, e1, e2, e3, e4⟩ := (keeps_at h hm hu hev).1 hK
  obtain ⟨l', d', g1, g2, g3, g4⟩ := (keeps_at h hm hu hev').1 hK'
  have hs := step_at hev; rw [e1] at hs
  have hs' := step_at hev'; rw [g1] at hs'
  rcases lt_trichotomy i' i with h3 | h3 | h3
  · exact (kept_after (counts_le w _) h3 hs' g2 g3 (by rw [e2]; rfl) e4).elim
  · exact h3
  · exact (kept_after (counts_le w _) h3 hs e2 e3 (by rw [g2]; rfl) g4).elim

/-- **An old slot which a step swallows.** -/
theorem board_kept (h : Ready x J w t) {j : ℕ} {a : F14.Side} {m : ℕ} (hm : m < (start J w).get a)
    (hp : entrySlot x J j = place (callerSplit (seeded J x.2) (root J w)) a m) {i l : ℕ} {d : SideLengths}
    (hs : (callerSteps (seeded J x.2) (root J w))[i]? = some (.bridge a l))
    (hd : runLengths (callerSplit (seeded J x.2) (root J w)) ((callerSteps (seeded J x.2) (root J w)).take i) = some d)
    (h1 : d.get a - l ≤ m)
    (h2 : m < (kept (callerSplit (seeded J x.2) (root J w)) (start J w) (callerSteps (seeded J x.2) (root J w)) i).get a) :
    (board w x j).1 = i + 1 := by
  have hk : 0 < x.1.1 := by have := h.two; omega
  have hlt : m < (rootFrame J w t).lengths.get a := by rw [← root_split h.target]; exact hm.trans_le (counts_le _ _ _)
  obtain ⟨u, hu⟩ : ∃ u, ((rootFrame J w t).sideList a)[m]? = some u := by
    rw [lengths_get] at hlt; exact ⟨_, List.getElem?_eq_getElem hlt⟩
  have hat : (root J w).targetAt (seeded J x.2) j = some u := by
    rw [targetAt_eq hk, hp, root_frame h.target, root_split h.target, rim_place _ _ hlt, hu]
  obtain ⟨ev, hev, hes⟩ : ∃ ev, (callerTrace (seeded J x.2) (root J w))[i]? = some ev ∧ ev.step = .bridge a l := by
    unfold callerSteps at hs
    rw [List.getElem?_map, Option.map_eq_some_iff] at hs
    exact hs
  have hK := (keeps_at h hm hu hev).2 ⟨l, d, hes, hd, h1, h2⟩
  have he : {i | ∃ i' ev t, i = i' + 1 ∧ (callerTrace (seeded J x.2) (root J w))[i']? = some ev ∧
      (root J w).targetAt (seeded J x.2) j = some t ∧ (detachedCaller (seeded J x.2) (root J w) ev).fresh = false ∧
      t ∈ (detachedCaller (seeded J x.2) (root J w) ev).eligible} = {i + 1} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨i, ev, u, rfl, hev, hat, hK.1, hK.2⟩, ?_⟩
    rintro q ⟨i', ev', u', rfl, f1, f2, f3, f4⟩
    obtain rfl := Option.some.inj (hat.symm.trans f2)
    rw [keeps_unique h hm hu hev f1 hK ⟨f3, f4⟩]
  unfold board
  rw [h.chosen]
  dsimp only
  rw [he, csInf_singleton, ite_eq_right (Nat.succ_ne_zero _)]

end CriticalFK.P1230
