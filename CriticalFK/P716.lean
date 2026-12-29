import CriticalFK.P493Plan

/-! P716: the deterministic assembly `P493.Gap6`. One sequence of parent frames serves for the spatial
clauses (level statements) and for both area inequalities (exterior transfer). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P716
open S48 P493

theorem Gap6_of : CriticalFK.P493.Gap6 := by
  intro hC hM hL hH hN hSel hExt Ω _ T ω L j hlev hcons _ hj hres hpinch harea ε hε
  have hp : ∀ n, 0 < L.size n := fun n => lt_of_lt_of_le two_pos (hlev.2.1 n).1
  obtain ⟨F, hF⟩ := hSel Ω T ω L j hlev hj hres hpinch
  choose J hJ using fun n => (hC (L.x n).1 (hp n)).1
  obtain ⟨H, hspace, hagree⟩ :=
    parent_spatial_frames hM hL hH hN T ω L hlev hcons F _ hF.1 J hJ hp
  rw [liftFamily_one T ω hj] at hspace
  filter_upwards [hspace ε hε, hExt Ω T ω L j hlev hj F hF H hagree harea ε hε] with n hs ha
  exact ⟨H n, hs, ha.1, ha.2⟩

#print axioms Gap6_of
end CriticalFK.P716
