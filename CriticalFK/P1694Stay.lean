import CriticalFK.P1694Marks
import CriticalFK.P1694Route

/-! P1694: which labels are still on the rim of the entry of a terminal. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

/-- A slot of the first rim which is on the boundary of a state was on the boundary at the start. -/
theorem old_rim {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x n = some c) {l : ℕ} {z}
    (hz : mosaicState x n l = some z) {u : ℕ} (hr : u ∈ c.originalRim) (hu : u ∈ z.disk.boundary) : u ∈ c.disk.boundary := by
  obtain ⟨d, -, hd⟩ := P964.boundary_slot hu
  obtain ⟨d', hd'⟩ := (P872.state_anti hc (Nat.zero_le l) (P874.requestState_zero hc) hz).2 ⟨d, rfl⟩
  have hd' : c.disk.dart d' = z.disk.dart d := hd'
  have h1 : sideNumber (c.disk.dart d') = u := by rw [hd', hd]
  have h2 := P964.slot_boundary ((P964.clear_mosaic n hc).rim d' (by rw [h1]; exact hr))
  rwa [h1] at h2

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

theorem Stops.state {j : ℕ} {ca z} (hs : Stops c P x m e s b ι j ca z) : mosaicState (x j) e (stp c P x m e s j) = some z := by
  rw [P874.requestState_eq hs.1, P874.requestTrace_eq hs.1]; exact hs.2.1

theorem Site.marks (K : Site c P x m t C i e s a v b ι θ) : Marks x t e a := P1694.marks K.ctx.run K.ctx.prop e a K.ctx.spot

/-- **Labels of the entry.** -/
theorem stay (K : Site c P x m t C i e s a v b ι θ) (j : ℕ) : ∀ᶠ n in (V : Filter ℕ), ∀ ca z u, Stops c P x m e s b ι n ca z → ca.targetAt (x n).2.1 j = some u →
    (u ∈ z.pointedDisk.boundary ↔ Keeps t a (After c P x m e s a) j) := by
  have hL := K.ctx.run.fine.extra.labels
  have M := K.marks
  obtain ⟨H, g, hF⟩ := K.ctx.run.base
  -- from the pointed disk to the state
  suffices h : ∀ᶠ n in (V : Filter ℕ), ∀ ca z u, Stops c P x m e s b ι n ca z → ca.targetAt (x n).2.1 j = some u →
      (u ∈ z.disk.boundary ↔ Keeps t a (After c P x m e s a) j) by
    filter_upwards [h, K.target] with n h1 h2 ca z u hs hu
    obtain ⟨t', -, h3⟩ := h2 ca z hs
    rw [pointed_mem (state_frame hs.1 hs.state h3).1]
    exact h1 ca z u hs hu
  have kid : ∀ {k}, Inherits t (P873.child a k) → Present t (P873.child a k) j → ∀ {I}, Cuts x a k I → ∀ᶠ n in atTop, ∀ ca u, mosaicCaller (x n) e = some ca →
      ca.targetAt (x n).2.1 j = some u → ∃ ev, (mosaicTrace (x n) e)[I n]? = some ev ∧ (detachedCaller (x n).2.1 ca ev).fresh = false ∧
        u ∈ ca.originalRim ∧ u ∈ ev.child.boundary := by
    intro k h1 h2 I hI
    filter_upwards [P1697.kid_label K.ctx.run K.ctx.spot h1 h2 hI] with n ⟨d, _, u', ev, _, q2, _, q4, _, _, q7, q8, q9, q10, _⟩ ca u hc hu
    obtain rfl : ca = d := Option.some.inj (hc.symm.trans q2)
    obtain rfl : u = u' := Option.some.inj (hu.symm.trans q10)
    exact ⟨ev, q4, q7, q8, q9⟩
  by_cases hk : Keeps t a (After c P x m e s a) j
  · simp only [hk, iff_true]
    by_cases hi : j = aim t a
    · filter_upwards [along M.aim] with n q1 ca z u hs hu
      obtain ⟨u', h1, h2⟩ := q1 ca hs.1
      rw [← hi] at h2
      obtain rfl : u = u' := Option.some.inj (hu.symm.trans h2)
      obtain ⟨h3, h4⟩ := state_frame hs.1 hs.state h1
      refine (P866.slots_boundary h3 u).1 ?_
      rw [← h4]; simp [SlotFrame.slots]
    · obtain ⟨k, ⟨h1, h2⟩, -⟩ := (aim_spec hL a).2.2.2 j hi hk.1
      obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step g hF K.ctx.node k
      have hI : Cuts x a k I := hI
      filter_upwards [along (kid h1 h2 hI), hk.2 k h1 h2 I hI] with n q1 q2 ca z u hs hu
      obtain ⟨ev, r1, r2, r3, r4⟩ := q1 ca u hs.1 hu
      exact kid_still hs.1 r1 r2 r3 r4 q2 hs.state
  · simp only [hk, iff_false]
    by_cases hp : Present t a j
    · obtain ⟨k, h1, h2, h3⟩ : ∃ k, Inherits t (P873.child a k) ∧ Present t (P873.child a k) j ∧ ¬ After c P x m e s a k := by
        by_contra h; push Not at h; exact hk ⟨hp, h⟩
      obtain ⟨I, -, -, -, hI⟩ := P1483.kid_step g hF K.ctx.node k
      have hI : Cuts x a k I := hI
      have hlt := ((after_or K.ctx k hI).resolve_left fun h => h3 h.1).2
      filter_upwards [along (kid h1 h2 hI), hlt] with n q1 q2 ca z u hs hu
      obtain ⟨ev, r1, r2, r3, r4⟩ := q1 ca u hs.1 hu
      exact kid_gone hs.1 r1 r2 r3 r4 q2 hs.state
    · filter_upwards [along (M.rim j)] with n q1 ca z u hs hu hub
      exact hp ((q1 ca u hs.1 hu).1 (old_rim hs.1 hs.state (P964.rim_of_target hu) hub))

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.stay
