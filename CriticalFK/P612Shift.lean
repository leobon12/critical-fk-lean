import CriticalFK.P612ShiftLength
import MoT.S03S2A

/-! P612: conjugating the geometric part of an outside match by translations. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41

def shiftHole (c : ℝ) (K : Set ℂ) : Set ℂ := (fun z : ℂ => z + c) ⁻¹' K
def shiftMap (c d : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := φ (z + c) - d

theorem shift_closedH (c : ℝ) (z : ℂ) : z + c ∈ closedH ↔ z ∈ closedH := by
  change 0 ≤ (z + c).im ↔ 0 ≤ z.im
  simp

theorem shift_H (c : ℝ) (z : ℂ) : z + c ∈ H ↔ z ∈ H := by
  change 0 < (z + c).im ↔ 0 < z.im
  simp

theorem shift_outside (c : ℝ) (K : Set ℂ) (z : ℂ) :
    z + c ∈ closedH \ K ↔ z ∈ closedH \ shiftHole c K := by
  simp only [Set.mem_sdiff, shift_closedH, shiftHole, mem_preimage]

theorem shift_conf (c : ℝ) : Conf (fun z : ℂ => z + c) hWin hWin :=
  ⟨by fun_prop, fun _ _ _ _ he => add_right_cancel he, fun z hz => (shift_H c z).2 hz⟩

theorem shift_geometry {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (c d : ℝ)
    (ht : ∀ s, len 2 s (chg 2 hWin (fun z : ℂ => z + c) h) =
      len 2 s (chg 2 hWin (fun z : ℂ => z + d) k))
    (hl : ∀ (s : Side) (x : ℝ), 0 < x → ((s.sign * x : ℝ) : ℂ) ∉ shiftHole c K →
      ∃ x' : ℝ, 0 < x' ∧ shiftMap c d φ ((s.sign * x : ℝ) : ℂ) = ((s.sign * x' : ℝ) : ℂ) ∧
        bank 2 (chg 2 hWin (fun z : ℂ => z + c) h) s (Ioc 0 x) =
        bank 2 (chg 2 hWin (fun z : ℂ => z + d) k) s (Ioc 0 x')) :
    OutsideMatch (chg 2 hWin (fun z : ℂ => z + c) h)
      (chg 2 hWin (fun z : ℂ => z + d) k)
      (shiftHole c K) (shiftHole d K') (shiftMap c d φ) := by
  have hclosed : IsClosed (shiftHole c K) ∧ IsClosed (shiftHole d K') :=
    ⟨M.closed.1.preimage (by fun_prop), M.closed.2.preimage (by fun_prop)⟩
  have hm (z : ℂ) (hz : z ∈ closedH \ shiftHole c K) :
      shiftMap c d φ z ∈ closedH \ shiftHole d K' := by
    apply (shift_outside d K' _).1
    simpa only [shiftMap, sub_add_cancel] using M.bij.mapsTo ((shift_outside c K z).2 hz)
  have hi : InjOn (shiftMap c d φ) (closedH \ shiftHole c K) := by
    intro z hz w hw he
    have he' : φ (z + c) = φ (w + c) := by
      simpa only [shiftMap, sub_add_cancel] using congrArg (fun u : ℂ => u + d) he
    exact add_right_cancel (M.bij.injOn ((shift_outside c K z).2 hz)
      ((shift_outside c K w).2 hw) he')
  have hd : DifferentiableOn ℂ (shiftMap c d φ) (H \ shiftHole c K) := by
    apply (M.conf.1.comp (by fun_prop) ?_).sub_const
    intro z hz
    exact ⟨(shift_H c z).2 hz.1, hz.2⟩
  have hh (z : ℂ) (hz : z ∈ H \ shiftHole c K) : shiftMap c d φ z ∈ H := by
    have := M.conf.2 ⟨(shift_H c z).2 hz.1, hz.2⟩
    change 0 < (φ (z + c)).im at this
    change 0 < (φ (z + c) - d).im
    simpa using this
  refine
    { closed := hclosed
      bij := ⟨hm, hi, ?_⟩
      cont := ?_
      inv := ?_
      conf := ⟨hd, hh⟩
      field := ?_
      total := ht
      length := hl }
  · intro z hz
    obtain ⟨w, hw, he⟩ := M.bij.surjOn ((shift_outside d K' z).2 hz)
    refine ⟨w - c, (shift_outside c K _).1 (by simpa using hw), ?_⟩
    simp only [shiftMap, sub_add_cancel, he, add_sub_cancel_right]
  · exact (M.cont.comp (by fun_prop) (fun z hz => (shift_outside c K z).2 hz)).sub continuousOn_const
  · obtain ⟨ψ, hc, he⟩ := M.inv
    refine ⟨shiftMap d c ψ, ?_, ?_⟩
    · exact (hc.comp (by fun_prop) (fun z hz => (shift_outside d K' z).2 hz)).sub continuousOn_const
    · intro z hz
      dsimp [shiftMap]
      rw [sub_add_cancel, he ((shift_outside c K z).2 hz), add_sub_cancel_right]
  · let U := win (H \ K)
    let V := win (H \ shiftHole c K)
    have hU : points U = H \ K := (P439.open_diff M).interior_eq
    have hV : points V = H \ shiftHole c K :=
      (QuantumZipper.isOpen_H.sdiff hclosed.1).interior_eq
    have hUH : U ≤ hWin := fun z hz => (interior_subset hz).1
    have hVH : V ≤ hWin := fun z hz => (interior_subset hz).1
    have hc : Conf (fun z : ℂ => z + c) V U := by
      refine ⟨by fun_prop, fun _ _ _ _ he => add_right_cancel he, ?_⟩
      rw [hV, hU]
      exact fun z hz => ⟨(shift_H c z).2 hz.1, hz.2⟩
    have hφ : Conf φ U hWin := by
      rw [show U = win (H \ K) from rfl]
      exact ⟨by rw [hU]; exact M.conf.1, by
        rw [hU]; exact M.bij.injOn.mono (P439.sub_closed K), by rw [hU]; exact M.conf.2⟩
    have hψ : Conf (shiftMap c d φ) V hWin :=
      ⟨by rw [hV]; exact hd, by rw [hV]; exact hi.mono (P439.sub_closed _), by rw [hV]; exact hh⟩
    change chg 2 V _ _ = restrictField V _
    calc
      chg 2 V (shiftMap c d φ) (chg 2 hWin (fun z : ℂ => z + d) k) =
          chg 2 V ((fun z : ℂ => z + d) ∘ shiftMap c d φ) k := chg_comp 2 (shift_conf d) hψ k
      _ = chg 2 V (φ ∘ (fun z : ℂ => z + c)) k :=
        S03S2.chg_congr' 2 (fun z _ => sub_add_cancel _ _) k
      _ = chg 2 V (fun z : ℂ => z + c) (chg 2 U φ k) := (chg_comp 2 hφ hc k).symm
      _ = chg 2 V (fun z : ℂ => z + c) (restrictField U h) := by rw [M.field]
      _ = chg 2 V (fun z : ℂ => z + c) h := S03S2.chg_rest 2 hc hUH h
      _ = restrictField V (chg 2 hWin (fun z : ℂ => z + c) h) :=
        (S03S2.rest_chg 2 (shift_conf c) hVH h).symm

end CriticalFK.P612
