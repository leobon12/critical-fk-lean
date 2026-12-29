import CriticalFK.P1494

/-! P1494: the official text `H19.GapTransfer`, after the repair of the window clause in place. -/
noncomputable section
namespace CriticalFK.P1494
open I01 P579

theorem Carried.of_official {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
    {d : ℕ} {a : Fin d} {z : BalancedCompletion red d} {φ σ N F} (h : H19.Carried red e r P y J a z φ σ N F) :
    P1494.Carried red e r P y J a z φ σ N F := ⟨h, h.wall⟩

theorem GapTransfer_official : CriticalFK.H19.GapTransfer := by
  intro red e r P y J budget hJ hp
  obtain ⟨h1, h2⟩ := P1494.GapTransfer_of red e r P y J budget hJ hp
  refine ⟨h1, fun ht R x hx hl => ?_⟩
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := h2 ht R x hx hl
  exact ⟨C, c1, c2, c3, c4, fun d a z φ σ N F hc => c5 d a z φ σ N F (.of_official hc)⟩

end CriticalFK.P1494
