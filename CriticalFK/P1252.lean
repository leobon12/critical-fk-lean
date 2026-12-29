import CriticalFK.P1252Main
import CriticalFK.P1209Plan

/-! P1252: `P1209.Gap4`, the boundary trace of the joint mean on the arcs inside the base side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1252
open S10 P801 P1018 P1065 P1209

/-- **The assigned piece of P1209.** -/
theorem Gap4_of : CriticalFK.P1209.Gap4 := by
  intro d P ℛ g v hd hm hb
  obtain ⟨P₀, B, hP₀, -, hPB, -, -, 𝒪, g', -, ho, hf, -, hv, -⟩ := hd.other
  have hP := hd.isBase.probability
  have hne : Nonempty d.Ω := @nonempty_of_isProbabilityMeasure d.Ω d.mΩ P hP
  have hac : P ≪ P₀ := by rw [hPB]; exact cond_absolutelyContinuous
  have key := @trace_core d.Ω ℛ 𝒪 d.mΩ d.standard hne P P₀ inferInstance inferInstance hac d.G
    d.wall d.other d.side d.oside d.K d.K' g g' d.shifts v
    (hm.isBase.measurable_wall.mono hm.base_le le_rfl) hm.measurable_other ho
    hd.measurable_shifts hm.full hf (ae_wall_valid hd.isBase) hv hd.lift hm.mean
    (hb.mono fun ω h hω => ⟨_, fun z hz => abs_le_max_abs_abs (h hω z hz).1 (h hω z hz).2⟩)
  filter_upwards [key] with ω h hω
  rw [gap_eq]
  exact h hω

#print axioms Gap4_of

end CriticalFK.P1252
