import CriticalFK.P1404Agree

/-! P1404: every caller at or above a request keeps its disk; if it is not a complete birth, it is unchanged. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- Two callers with one disk, equal unless they are complete births. -/
structure Twin (x : PalmSample) (u : Seeds) (c c' : FanCaller (ST1.representative x.2.1.1.1)) : Prop where
  disk : c'.disk = c.disk
  fresh : c'.fresh = c.fresh
  pool : c'.poolKey = c.poolKey
  same : c.fresh = false → c' = c ∧ c.target (P1302.setTape x u).2.1 = c.target x.2.1

theorem twin_fresh (x : PalmSample) (u : Seeds) (D b) :
    Twin x u (freshCaller x.2.1 D b) (freshCaller (P1302.setTape x u).2.1 D b) := ⟨rfl, rfl, rfl, fun h => by cases h⟩

section
variable {u : Seeds} (A : Alive x P q m) (H : Hidden x P q m u)
include A H

theorem twin_of {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : Plain r) {n : S12.Address} (hn : Under n r.address) {c}
    (hc : mosaicCaller x n = some c) : ∃ c', mosaicCaller (P1302.setTape x u) n = some c' ∧ Twin x u c c' := by
  rcases P1311.address_cases n with rfl | rfl | ⟨b, s, rfl⟩
  · obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hc
    have hp' : embeddedCut (markedLoop (P1302.setTape x u)) = some pair := hp
    cases Option.some.inj h
    refine ⟨freshCaller (P1302.setTape x u).2.1 pair.1 true, ?_, twin_fresh x u _ _⟩
    unfold mosaicCaller; rw [hp']; rfl
  · obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hc
    have hp' : embeddedCut (markedLoop (P1302.setTape x u)) = some pair := hp
    cases Option.some.inj h
    refine ⟨freshCaller (P1302.setTape x u).2.1 pair.2 true, ?_, twin_fresh x u _ _⟩
    unfold mosaicCaller; rw [hp']; rfl
  · obtain ⟨c0, f, κ, ρ, l', e, hc0, h0, hκ, hj, he, hde⟩ := child_read hc
    have hN := needs_child (P := P) (m := m) hi hr hn hc he (by rw [hde, P505.detachedCaller_disk])
    have hc0' := (caller_agree A H b hN).trans hc0
    refine ⟨_, child_agree A H hN hc0 hc0' h0 hκ hj he, ?_⟩
    subst hde
    rcases detached_cases (k := x.1) x.2.1.1 c0 e with ⟨D, b', h⟩ | ⟨d, h, hk, hr'⟩
    · have h1 : detachedCaller x.2.1 c0 e = freshCaller x.2.1 D b' := h x.2.1.2
      have h2 : detachedCaller (P1302.setTape x u).2.1 c0 e = freshCaller (P1302.setTape x u).2.1 D b' := h u
      rw [h1, h2]; exact twin_fresh x u _ _
    · have h1 : detachedCaller x.2.1 c0 e = d := h x.2.1.2
      have h2 : detachedCaller (P1302.setTape x u).2.1 c0 e = d := h u
      rw [h1] at hc ⊢
      rw [h2]
      refine ⟨rfl, rfl, rfl, fun hf => ⟨rfl, ?_⟩⟩
      have h1 : ∀ j, targetSeed u d.poolKey j = targetSeed x.2.1.2 d.poolKey j := by
        intro j
        obtain ⟨b', d', hb, hd', hk', hne⟩ := pool_origin _ hc
        obtain ⟨l2, hN2⟩ := needs_up A hi hr hb hn (hne hf)
        rw [← hk']
        exact H.slot hN2 hd' 2 (.inr rfl) j
      have h2 : d.targetAt (P1302.setTape x u).2.1 = d.targetAt x.2.1 := by
        funext j
        change (cyclicSlot d.originalRim.length (targetSeed u d.poolKey j)).bind _ = _
        rw [h1]; rfl
      unfold FanCaller.target; rw [h2]; rfl

end

theorem take_under (n : S12.Address) (i : ℕ) : n.take i = [] ∨ Under (n.take i) n := by
  induction n using List.reverseRecOn with
  | nil => exact .inl (by simp)
  | append_singleton l s ih =>
    by_cases hi : i ≤ l.length
    · rw [List.take_append_of_le_length hi]
      refine ih.elim .inl fun h => ?_
      by_cases hl : l = []
      · subst hl; exact .inl (by simp)
      · exact .inr (h.tail ⟨s, by simp [child, hl]⟩)
    · right
      rw [List.take_of_length_le (by simp; omega)]
      exact .refl

end CriticalFK.P1404
