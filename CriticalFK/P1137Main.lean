import CriticalFK.P1137Transport
import CriticalFK.P1098Plan

/-! P1137: every planar side gives an open side in a fixed chart, with the same success event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
namespace CriticalFK.P1137
open S10 P25 P1020 P1098

/-- The open side in the chart `φ`. The record, the event, and the sign are unchanged. -/
def side (D : DiskSample) (N : PlanarSide D) {φ : ℂ → ℂ}
    (hφ : IsConformalBijection φ (points hWin) (points D.U)) : OpenSide D where
  chart := φ
  conformal := hφ
  record := N.record
  G := N.G
  B ω := rem φ (N.W ω)
  g ω := fieldH hφ D.c (N.g ω)
  v ω y := N.v ω (φ y) - D.c
  σ := N.σ
  sign := N.sign
  local_set :=
    { le := N.full.le
      meas := (measurable_rem hφ).comp N.full.om
      rel := fun _ => rem_open hφ _
      gm := (measurable_fieldH hφ D.c).comp N.full.gm
      cond := side_cond hφ N.full N.sub D.c
      harm := N.mean.mono fun ω h => side_harmonic hφ (N.sub ω) h.1 D.c
      eq := N.mean.mono fun ω h ψ hψ => side_mean hφ (N.sub ω) D.c h.1 h.2 ψ hψ
      cells := N.cells.mono fun ω h => side_cells hφ (N.sub ω) h }
  success := N.success
  connected := N.connected.mono fun ω h hG => side_connected hφ (N.sub ω) (h hG)
  bound := N.bound.mono fun ω h hG y hy => by
    rw [compl_rem hφ (N.sub ω)] at hy
    exact h hG _ hy.2
  endpoint := N.endpoint.mono fun ω h hG => by
    rw [image_rem hφ (N.sub ω)]
    exact h hG

theorem Gap3_of : CriticalFK.P1098.Gap3 := by
  intro D N
  obtain ⟨φ, hφ⟩ := exists_chart (U := D.U) D.bounded
  exact ⟨side D N hφ, rfl⟩

#print axioms Gap3_of
end CriticalFK.P1137
