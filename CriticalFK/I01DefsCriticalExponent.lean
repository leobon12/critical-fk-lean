import CriticalFK.ST2Metric

/-! The exponent of the critical metric, for Sections 10.5 and 11. -/
namespace CriticalFK.I01

/-- `ξ` is the exponent of the critical metric, the one of (9.13). The good-time budget is below every
multiple of a crossing cost only for exponents below THIS number; for a free `ξ` the statements of
Section 10.5 and those which rest on them are false. It exists (`S02.CriticalMetricExists`) and is
above `1/4` (`S19.L10_1`). -/
def CriticalExponent (ξ : ℝ) : Prop :=
  ∃ (h : 0 < ξ) (D : ST2.DGMetric), ST2.IsCriticalDG ⟨ξ, h⟩ D

/-- One number serves: it is above `1/4` as well, so `exists_closeExponents` applies. -/
theorem exists_criticalExponent (h : ∃ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D)
    (h1 : ∀ ξ : Set.Ioi (0 : ℝ), SupercriticalLQGUniqueness.IsLFPPExponent ξ 2 → (1 / 4 : ℝ) < ξ.val) :
    ∃ ξ : ℝ, CriticalExponent ξ ∧ 1 / 4 < ξ := by
  obtain ⟨ξ, D, hD⟩ := h
  exact ⟨ξ.1, ⟨ξ.2, D, hD⟩, h1 ξ hD.1⟩

end CriticalFK.I01
