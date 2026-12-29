import CriticalFK.P350Circles

/-! P350: a density budget bounds extremal length from below (the content of C8.4). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P350
open CriticalFK.S15 CriticalFK.S16 CriticalFK.P30

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

theorem le_EL_of_budget {Γ : Set (Curve ST2.Sphere)} {a E : ℝ≥0∞} (hE : 0 < E) (hE' : E < ∞)
    (h : ELBudget Γ a E) : a ^ 2 / E ≤ extremalLength roundArea Γ := by
  obtain ⟨ρ, h1, h2, h3⟩ := h
  exact le_extremalLength ⟨ρ, h1⟩ h1.1 hE.ne' hE'.ne h2 h3

theorem ringBudgets (f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere) (h : DensityBudgets f) : RingBudgets f := by
  refine ⟨fun δ hδ => ?_, fun χ hχ K hK q hq => ?_⟩
  · obtain ⟨a, E, ha, hE, hE', hn⟩ := h.1 δ hδ
    exact ⟨a ^ 2 / E, ENNReal.div_pos (pow_ne_zero 2 ha.ne') hE'.ne,
      hn.mono fun n hn => le_EL_of_budget hE hE' hn⟩
  · obtain ⟨a, E, ha, hE, hE', hn⟩ := h.2 χ hχ K hK q hq
    exact ⟨a ^ 2 / E, ENNReal.div_pos (pow_ne_zero 2 ha.ne') hE'.ne,
      fun x r hr hx => (hn x r hr hx).mono fun n hn => le_EL_of_budget hE hE' hn⟩

end CriticalFK.P350
