import CriticalFK.P221Plan
import CriticalFK.P220Reach
import CriticalFK.P221GlobalMesh

/-! `P221.Gap1`: the geometry of the selected walls and the finite depth of every
occupied slot. `S10.U6_1a` is now the repaired statement `S43.U6_1a`, which is proved
(`P201.U6_1a_new`), so that it is not a hypothesis here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace CriticalFK.P734

/-- One good sample has the geometry which the plan of P221 reads. -/
theorem planGeometry {J : S10.AuxiliaryField} (N : P220.Nice J)
    (h : S10.CompatibleSystem J (S10.walls false J) (S10.walls true J)) :
    P221.PlanGeometry J := by
  have hP := P220.planar_comparison N.valid N.even_odd h
  exact ⟨N.valid, hP, fun _ hd _ _ hr hb => P220.depth_finite N hd hr hb,
    fun base W hW _ s => P202.sideWindow_nonempty (hP.valid base W hW) s⟩

/-- **`P221.Gap1`.** L6.9 comes from P6.1 and L6.8 (P215). -/
theorem Gap1_of (h0 : CriticalFK.S02.CLE4SphereLaw) (h1 : CriticalFK.S10.P6_1) :
    CriticalFK.P221.Gap1 := by
  intro h8
  filter_upwards [P220.ae_nice h0 P201.U6_1a_new h1
    (P215.L6_9_of_geometry P201.U6_1a_new h1 h8), h1.2.2.2.1] with J hN hg
  exact planGeometry hN hg.1

#print axioms Gap1_of

end CriticalFK.P734
