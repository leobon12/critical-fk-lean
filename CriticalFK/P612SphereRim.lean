import CriticalFK.P613Exterior
import CriticalFK.P612Laws

/-! P612: fixed-root uniqueness for cuts of the sphere. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem sphere_rim_unique {h : Fld deletedPlane} {Γ : LoopCollection} {L : Loop} {p : ℂ}
    {O O' : Rim} {I I' : Core}
    (H : LoopHole deletedPlane pole h Γ L p O I)
    (H' : LoopHole deletedPlane pole h Γ L p O' I') : O = O' := by
  have hp : pole ∉ L.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  obtain ⟨a, ha, -, hfields, hloops, -⟩ := H.outer
  obtain ⟨b, hb, -, hfields', hloops', -⟩ := H'.outer
  have hq : O.1 = 0 := norm_eq_zero.1
    (P613.inverse_edge_sphere H.simple hp H.around ha).1
  have hq' : O'.1 = 0 := norm_eq_zero.1
    (P613.inverse_edge_sphere H'.simple hp H'.around hb).1
  have hqq := hq.trans hq'.symm
  obtain ⟨-, he⟩ := P613.outer_chart_unique (Or.inr rfl) H.simple H.sub H.around ha hb
  apply Prod.ext hqq
  apply Prod.ext
  · rw [hfields, hfields', ← hqq]
    funext n
    unfold rimFields
    split_ifs with hn
    · apply S03S2.chg_congr'
      rw [P615.points_ringWin]
      intro z hz
      exact he (Or.inl ⟨hn.trans_lt hz.1, hz.2⟩)
    · rfl
  · rw [← hqq] at hloops' hb
    exact loopsBy_unique (atInfinity_injOn (hb.inj.mono subset_union_left))
      (loopsBy_congr (atInfinity_eqOn (he.mono subset_union_left)) hloops) hloops'

theorem window_cut_unique_at_root {W : Window} {ρ : Sph}
    (hW : (W = pWin ∧ ρ = pt 1) ∨ (W = deletedPlane ∧ ρ = pole))
    {h : Fld W} {Γ : LoopCollection} {L : Loop} {p : ℂ}
    {O O' : Rim} {I I' : Core}
    (H : LoopHole W ρ h Γ L p O I) (H' : LoopHole W ρ h Γ L p O' I') :
    (O, I) = (O', I') := by
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact cut_unique_at_root H H'
  · exact Prod.ext (sphere_rim_unique H H') (core_unique H H')

end CriticalFK.P612
