import CriticalFK.P1931Match
import CriticalFK.P1927Tips

/-! P1931: the tips before and after the step of the aperture are far; the repaired `P1488.GapSeam`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

/-- An empty rest after a bridge is an end of the active edge. -/
theorem empty_tip {T C E : EmbeddedDisk M} (hT : DiskGeometry T) {side : F14.Side} {j : ℕ} (h : EmbeddedStep T (.bridge side j) C E) (h0 : E.filling.1 = 0) :
    E.tip ∈ T.slotTrace 0 := by
  have key : ∀ {A B : EmbeddedDisk M} (h : EmbeddedBridge T.rootState A B), (A.filling.1 = 0 → A.point ∈ T.slotTrace 0) ∧ (B.filling.1 = 0 → B.point ∈ T.slotTrace 0) := by
    rintro A B ⟨(a : BridgeDart A.filling.2 B.filling.2 ≃ DiskDart T.filling.2), hj, -, -, -, -, hA, hB⟩
    have hj' := P1284.active_join hT.injective hj
    have pos : 0 < T.filling.1 := pos_of_dart (a (.inr false))
    have e1 : T.slotTrace 0 = tutteSideTrace M (T.dart (a (.inr false))) := slotTrace_some (hj'.2.2.2 0 pos)
    have e2 : T.dart (a (.inr true)) = tutteFlip M (T.dart (a (.inr false))) := by
      have h1 : a (.inr true) = diskFlip T.filling.2 (a (.inr false)) := hj'.1 (.inr false)
      exact (congrArg T.dart h1).trans (hT.flip _)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hA h, e1, ← trace_flip, ← e2]; exact sideOrigin_mem_trace M _
    · rw [hB h, e1]; exact sideOrigin_mem_trace M _
  have e1 : E.tip = E.point := by
    have := tip_slot E
    rwa [point_tip h0] at this
  rw [e1]
  cases side
  · obtain ⟨-, h1⟩ := h
    exact (key h1).2 h0
  · obtain ⟨-, D, ⟨h2, -, -, h3⟩, h1⟩ := h
    have h4 : D.filling.1 = 0 := by omega
    rw [ite_eq_left h4] at h3
    rw [h3]; exact (key h1).1 h4

section Main
variable {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁')

/-- A point of a far side is read at a far place. -/
theorem core_of {s' : TutteSide M'} (hc : Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s') {x} (hx : x ∈ tutteSideTrace M' s') :
    ∃ f p, flagInclusion M'.1.val f p = x ∧ Core (Far W e r P) (Rel W W' e r P) (Out W W' e r P) (f, p) := by
  obtain ⟨t', rfl⟩ : ∃ t', bs M' t' = s' := by
    rcases hc with ⟨t', h, -⟩ | ⟨s, ⟨-, t', -, -, h⟩, -⟩ <;> exact ⟨t', h⟩
  obtain ⟨u, p, h1, h2, rfl⟩ := base_pt hx
  rw [← h1] at hc
  refine ⟨u, p, rfl, (cls_far hc).imp_right fun ⟨t, h3, h4, h5⟩ => ⟨t, h3, subset_fat _ _ (h5 (on_base ?_))⟩⟩
  rw [bi_sim h4]; exact h2

include D in
/-- **The two tips of the step of the aperture are read at far places.** -/
theorem seam_tips : SeamTips W W' e r P := by
  intro hA u hu
  have hk' := D.tw.ok'
  have w' := mainW hk'
  have c' := hk'.cuts
  obtain ⟨S, H, -⟩ := main_duo D.big D.tw D.disj
  have cut : ∀ x, x = W'.step ∨ x = W'.step + 1 → x ≤ W'.base - outerCut e r false ∨ W'.base + outerCut e r true ≤ x := by
    intro x hx
    rcases hk'.kind with hp | hp
    · have := (hk'.past hp).1; omega
    · have := (hk'.future hp).1; omega
  -- a polygon with slots
  have main : ∀ x, x = W'.step ∨ x = W'.step + 1 → 0 < (W'.main.state x).filling.1 → ∀ z ∈ (W'.main.state x).slotTrace 0,
      z ∈ W'.disk.cell ∧ ∃ f p, flagInclusion M'.1.val f p = z ∧ Core (Far W e r P) (Rel W W' e r P) (Out W W' e r P) (f, p) := by
    intro x hx pos z hz
    have hl : x ≤ W'.trace.steps.length := by omega
    obtain ⟨s', hs⟩ := sd_exists _ pos
    rw [sd_trace hs] at hz
    exact ⟨state_cell hk' hl (sd_mem hs) hz, core_of (far_zero D.big H hl (cut x hx) pos hs) hz⟩
  have g := w'.geo _ hA.le
  have st := w'.step _ hA
  rcases hu with rfl | rfl
  · exact main _ (.inl rfl) (step_facts g st).1.pos _ (tip_slot _)
  · rcases Nat.eq_zero_or_pos (W'.main.state (W'.step+1)).filling.1 with h0 | h0
    · refine main _ (.inl rfl) (step_facts g st).1.pos _ ?_
      generalize hg : P1927.stp W'.trace W'.step = q at st
      rcases q with ⟨side, j⟩ | ⟨side, runs⟩
      · exact empty_tip g st h0
      · exfalso
        rcases hk'.kind with hp | hp
        · obtain ⟨l, g, D'⟩ := ring_data hk' D.big hp
          have r1 := D'.room
          obtain ⟨-, -, -, j, hj, -⟩ := D'.old g (by omega) (by omega) true
          omega
        · exact loss_bridge hk' hp hA side runs hg
    · exact main _ (.inr rfl) h0 _ (tip_slot _)
end Main

/-- **`P1488.GapSeam` with the missing hypothesis that the near and the far set of the first stage are disjoint.** -/
theorem GapSeam_repaired : CriticalFK.P1927.GapSeam := by
  intro e d he hh
  obtain ⟨L, hL⟩ := data_large he.1 hh
  refine ⟨L, fun r P hr hP n n' M M' W W' R tw ap => ?_⟩
  obtain ⟨N, F, κ, d', Λ, c, δ₀, δ₁, δ₀', δ₁', D⟩ := hL r P hr hP n n' M M' W W' R tw ap
  exact ⟨match_seam D, seam_tips D⟩

end CriticalFK.P1931
