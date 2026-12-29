import CriticalFK.P1020Plan

/-! Initial proof outline: construct a whole surviving side, then select
one deterministic point. The success event is never used to condition the
fresh marginal. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal
namespace CriticalFK.P1098
open P1020 S10

/-- A connected surviving side, before choosing the deterministic probe. -/
structure OpenSide (D : DiskSample) where
  chart : ℂ → ℂ
  conformal : IsConformalBijection chart (points hWin) (points D.U)
  record : MeasurableSpace D.Ω
  G : Set D.Ω
  B : D.Ω → Set ℂ
  g : D.Ω → HField
  v : D.Ω → ℂ → ℝ
  σ : ℝ
  sign : σ = 1 ∨ σ = -1
  local_set : P25.LSet (mΩ := D.mΩ) record D.P
    (fun ω => P25.fieldH conformal D.c (D.h ω)) B g v
  success : MeasurableSet[record] G
  connected : ∀ᵐ ω ∂D.P, ω ∈ G → IsConnected (H \ B ω)
  bound : ∀ᵐ ω ∂D.P, ω ∈ G → ∀ y ∈ H \ B ω,
    2 * heightGap ≤ σ * v ω y
  endpoint : ∀ᵐ ω ∂D.P, ω ∈ G →
    (closure (pt '' (chart '' (H \ B ω))) ∩ frontier (onSphere D.U)).Nonempty

/-- The initial two-stage outline; the construction is further divided
into kernel, random-chart, and fixed-chart obligations in the final plan. -/
theorem Gap3_outline
    (construct : ∀ (D : DiskSample) (S : StepRecord D), 0 < D.P S.G →
      ∃ (D' : DiskSample) (N : OpenSide D'), 0 < D'.P N.G)
    (select : ∀ (D : DiskSample) (N : OpenSide D), 0 < D.P N.G →
      ∃ M : SideProbe D, 0 < D.P M.G) : P1020.Gap3 := by
  intro D S hS
  obtain ⟨D', N, hN⟩ := construct D S hS
  obtain ⟨M, hM⟩ := select D' N hN
  exact ⟨D', M, hM⟩

#print axioms Gap3_outline
end CriticalFK.P1098
