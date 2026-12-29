import CriticalFK.P2270Geom
import CriticalFK.P2257
import CriticalFK.P2261

/-! P2270, part 7: a jump which reads a label at a positive position is a bridge, and the label is the paired slot (`read`): the active slot stands at the position 0 of a passage and is no label
of a slice. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2270
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

section
variable (E : P2263.Sure p ω h m) (Z : P1644.Set3 p ω m) (N : P2261.New p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true)
  {i0 k : ℕ} {r0 : MosaicRequest} (h0 : (mosaicRequests h)[i0]? = some r0) (hr0 : r0.isSweep = true ∨ r0.isChunk = true) (hk : k < 2)
  {v d : ℕ → ℕ} (hv : ∀ᶠ j in atTop, (v j, d j) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i0, true, k)) (hd : ∀ᶠ j in atTop, 0 < d j)
include E Z N hi hj h0 hr0 hk hv hd

/-- **A label at a positive position is not the active slot.** -/
theorem not_active : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j) = some z → v j ≠ z.frame.active := by
  rcases hr0 with hr0 | hr0
  · obtain ⟨n, t, u, rfl⟩ : ∃ n t u, r0 = .sweep n t u := by cases r0 <;> first | (cases hr0; done) | exact ⟨_, _, _, rfl⟩
    rcases source_eq (m := m) h0 k with ⟨s0, hs⟩ | hs
    swap
    · obtain ⟨j, h1⟩ := hv.exists
      rw [hs] at h1; cases h1
    simp only [hs] at hv
    rcases P2257.active_off E.gen.env Z h0 s0 hi rfl hj with ⟨rfl, hu⟩ | off
    · filter_upwards [sweep_states E.gen.env h0, hv, hu, hd] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ q1 hu hd y hy e
      rw [← hu] at hy
      cases h4.symm.trans hy
      obtain ⟨-, -, m2, -⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)
      have := ((m2 (d j)).1 ⟨d j, rfl, e ▸ q1⟩).1
      omega
    · filter_upwards [off, hv] with j h1 h2 y hy e
      exact h1 y hy (e ▸ List.mem_map.2 ⟨_, h2, rfl⟩)
  · filter_upwards [P2261.slice_off E.gen.env N h0 hr0 hk hi hj, hv] with j h1 h2 y hy e
    exact h1 y hy (e ▸ List.mem_map.2 ⟨_, h2, rfl⟩)

/-- **The jump is a bridge, and the label is its paired slot.** -/
theorem read {l : ℕ} (hq : ∀ᶠ j in atTop, ∃ b, (v j, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, l)) :
    (∃ a κ, r = .bridge a κ) ∧ ∃ s, Pair p ω h m r.address i s v := by
  have F := jump_facts E.gen.env hi rfl hj
  have A : ∀ᶠ j in atTop, ∃ c z e s q, mosaicCaller (p.finite j ω) r.address = some c ∧ 0 < (mosaicTrace (p.finite j ω) r.address).length ∧ jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧
      e.step = .bridge s q ∧ (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some (v j) := by
    filter_upwards [P2257.jump_reads E.gen.env hi rfl hj l, hq, not_active E Z N hi hj h0 hr0 hk hv hd] with j ⟨c, z, e, h1, h2, h3, h4⟩ ⟨b, h5⟩ h6
    obtain ⟨-, h7 | ⟨s, q, h7, h8⟩⟩ := h4 _ _ h5
    · exact (h6 z h3.1 h7).elim
    · exact ⟨c, z, e, s, q, h1, h2, h3, h7, h8⟩
  constructor
  · by_contra hne
    have hr : P865.isRing r = true := by cases r <;> first | (cases hj; done) | rfl | exact (hne ⟨_, _, rfl⟩).elim
    obtain ⟨s, hs⟩ := ring_side E.gen.env hi rfl hj hr
    obtain ⟨j, ⟨c, z, e, s', q, h1, h2, h3, h4, h5⟩, h6⟩ := (A.and hs).exists
    obtain ⟨_, h7⟩ := h6 z e h3
    rw [h4] at h7; cases h7
  · obtain ⟨s, hs⟩ := bridge_side E.gen.env.set hi rfl hj (A.mono fun j ⟨c, z, e, s, q, h1, _, h3, h4, _⟩ => ⟨c, z, e, s, q, h1, h3, h4⟩)
      (F.mono fun j ⟨_, _, _, _, _, h, _⟩ => h)
    refine ⟨s, ?_⟩
    filter_upwards [A, hs, F] with j ⟨c, z, e, s', q, h1, h2, h3, h4, h5⟩ h6 ⟨_, _, _, _, _, h7, _⟩
    obtain ⟨q', h8⟩ := h6 z e h3
    rw [h4] at h8; cases h8
    have h9 : stp p ω h m r.address (.afterJump i) j = stp p ω h m r.address (.beforeJump i) j + 1 := after_eq h7
    refine ⟨c, z, e, q, h1, h2, h3, h4, h9, ?_, h5⟩
    obtain ⟨_, -, -, -, -, h10⟩ := step_data h1 h3.2
    rw [P2263.lw_len, h9]
    exact congrArg Nat.cast (sideLen_eq h10 s)
end

end CriticalFK.P2270
