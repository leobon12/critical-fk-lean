import CriticalFK.S44StatementsNest
import CriticalFK.P110Label

/-! P468: the source marginal and the field in the rooted half-plane chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P468

/-- Forgetting the prescribed target leaves the sampled source root. -/
theorem J_source (γ : ℝ) (p : ℝ × ℝ) :
    (S05.J γ p).map Prod.fst = S05.K γ (p.1 + p.2) :=
  P91.prescribed_fst (p.1 / (p.1 + p.2))

theorem J_source_lintegral (γ : ℝ) (p : ℝ × ℝ) {f : S05.D → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ d, f d.1 ∂S05.J γ p = ∫⁻ d, f d ∂S05.K γ (p.1 + p.2) := by
  rw [← J_source γ p, lintegral_map hf measurable_fst]

theorem measurable_rootedDisk (e : Bool) : Measurable fun h => S44.rootedDisk h e :=
  ((P101.measurable_diskState 2).comp (measurable_chg 2 S06P9.conf_exp)).prodMk
    measurable_const

/-- The unit-disk field of `rootedDisk` is the Cayley pullback of its half-plane field. -/
theorem rootedDisk_unit (h : HField) (e : Bool) :
    S05.unitField 2 (S44.rootedDisk h e).1 = chg 2 dWin S04.uncayley h := by
  change P110.unitOf 2 (MoT.Anc6.toStrip 2 h) = _
  rw [P110.unit_half, S06P9.ofStrip_toStrip]

end CriticalFK.P468

#print axioms CriticalFK.P468.J_source_lintegral
#print axioms CriticalFK.P468.rootedDisk_unit
