import CriticalFK.P801Plan
import CriticalFK.P208Labels

/-! The marking step uses actual traces in one common real lift. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1021
open S10 P801

theorem realSideMean_eq_of_shift {W V : S10.Wall} (hW : W.Valid)
    {h k : PlaneField} {d : ℝ} (hk : k = shift h d)
    (hh : IsActualLevel h W (actualLevel h W))
    (hv : IsActualLevel k V (actualLevel k V))
    {s t : Side} (he : W.side s = V.side t) :
    realSideMean h W s + d = realSideMean k V t := by
  have hc : sideChart W s = sideChart V t := by simp only [sideChart, he]
  have H := P205.trace_shift (P205.sideChart_spec hW s).1 (hh.2 s) d
  rw [← hk, hc] at H
  exact P205.trace_unique H (hv.2 t)

theorem sameWall_of_actual_lifts {W V : S10.Wall}
    (hW : W.Valid) (hV : V.Valid) (he : W.loop = V.loop)
    (hWl : 0 ≤ W.level ∧ W.level < 4) (hVl : 0 ≤ V.level ∧ V.level < 4)
    {h k : PlaneField} {j : ℤ} (hk : k = shift h ((j : ℝ) * commonPeriod))
    (hh : IsActualLevel h W (actualLevel h W))
    (hv : IsActualLevel k V (actualLevel k V)) : SameWall W V := by
  have H := fun s t he => realSideMean_eq_of_shift hW hk hh hv (s := s) (t := t) he
  rcases P208.sides_eq_or_swap hW hV he with hsame | hswap
  · have hd := H Side.left Side.left hsame.1
    obtain ⟨m, hm⟩ := hh.1
    obtain ⟨n, hn⟩ := hv.1
    have heq : W.level + 4 * (m + j - n) = V.level := by
      have hr : ((W.level : ℝ) + 4 * (m + j - n) - V.level) * heightGap = 0 := by
        simp only [realSideMean, sideHeight, Side.sign] at hd
        rw [hm, hn] at hd
        simp only [integerHeight, commonPeriod] at hd
        linear_combination hd
      have hz := (mul_eq_zero.mp hr).resolve_right (ne_of_gt heightGap_pos)
      exact_mod_cast (show (W.level : ℝ) + 4 * (m + j - n) = V.level by linarith)
    exact ⟨he, hsame.1, by omega⟩
  · have h1 := H Side.left Side.right hswap.1
    have h2 := H Side.right Side.left hswap.2
    simp only [realSideMean, sideHeight, Side.sign] at h1 h2
    exfalso
    linarith [heightGap_pos]

theorem sameSystem_of_actual_lifts {p : Bool} {a b : ST3.Sphere}
    {h k : PlaneField} {S T : WallSystem} {j : ℤ}
    (hS : ValidSystem p S) (hT : ValidSystem p T)
    (hk : k = shift h ((j : ℝ) * commonPeriod))
    (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy b k T)
    (he : P208.SameLoops S T) : SameSystem S T := by
  have H : ∀ W V, Occurs S W → Occurs T V → W.loop = V.loop → SameWall W V := by
    intro W V hW hV hv
    exact sameWall_of_actual_lifts (hS.1 W hW).1 (hT.1 V hV).1 hv
      (hS.1 W hW).2.2 (hT.1 V hV).2.2 hk (hs.1 W hW) (ht.1 V hV)
  constructor
  · intro W hW
    obtain ⟨V, hV, hv⟩ := he.1 W hW
    exact ⟨V, hV, H W V hW hV hv⟩
  · intro V hV
    obtain ⟨W, hW, hv⟩ := he.2 V hV
    exact ⟨W, hW, H W V hW hV hv⟩

end CriticalFK.P1021
