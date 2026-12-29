import CriticalFK.P1492Names
import CriticalFK.P580Budget

/-! P1492: `CriticalFK.H19.GapPlain`, names and completions without a helper. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P1492
open I01 P579

theorem GapPlain_of : CriticalFK.H19.GapPlain := by
  intro _
  refine ⟨nameAll, fun c buffers s e a level _ hs he hh hl => ?_⟩
  have e0 : (0:ℝ) < e.regime.eta := by exact_mod_cast he.1.1
  filter_upwards [hl, P580.levelTime_large hs (1 / e.regime.eta)] with n hn hbig
  intro r P y hy R hR J hJ hd
  have hi : 1 ≤ innerCut e r := by
    refine Nat.le_floor ?_
    have := (div_le_iff₀' e0).1 (hbig _ hn)
    exact_mod_cast this
  obtain ⟨hr, hP, h⟩ := room_of he hy
  have N := nums_of he hr hP h h hR rfl
  obtain ⟨x, hx1, hx2⟩ := names_exist he hh hJ hi hd hP hr h hR
  refine ⟨sample_ends hh hi N.io₁ N.io₂ N.cut.1 N.cut.2, x, hx1, hx2, fun z hz1 hz2 => ?_⟩
  exact carried_plain he hh hJ hi hd hP hr h (room_of he hz2).2.2 hR (P1488.record_eq nameAll hz1)

end CriticalFK.P1492

#print axioms CriticalFK.P1492.GapPlain_of
