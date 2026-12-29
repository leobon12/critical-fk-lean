import CriticalFK.P225Portions
import CriticalFK.P225Protection
import CriticalFK.S11StatementsPaths

/-! A repaired deterministic growth interface. The finite prime-coordinate lift
and its target-side condition are explicit; `CompatibleAt` alone supplies neither. -/
noncomputable section
open Set Topology IGBlueprint
open scoped NNReal ENNReal
namespace CriticalFK.P225
open S11

/-- Geometric input in the artificial prime chart, up to and including the stop.
`AdmissibleLift` asks for continuity, simplicity, upper-half-plane confinement,
future accessibility and no boundary interval. It assumes no Loewner conclusion. -/
def ProtectedPrimeLift (T : ProtectionCode) (p : DirectedPortion) (σ e : ℝ) : Prop :=
  ∃ γ : ℝ → ℂ, AdmissibleLift γ (e - σ) ∧
    ∀ s ∈ Icc 0 (e - σ), T.chart (pt (γ s)) = p.run (σ + s)

/-- Proposed replacement for `S11.U6_loewnerGrowth`: retain its entire conclusion
and require the actual geometric properties of the lifted protected trace. -/
def U6_loewnerGrowth_withPrimeLift : Prop :=
  ∀ (V U : Window) (f : SphereMap) (T : ProtectionCode)
    (p : DirectedPortion) (σ : ℝ), T.Fits V U f p σ →
    ProtectedPrimeLift T p σ (protectionEnd U f T p σ 1) →
    ∃ a : Stage, ∃ clock : ℝ → ℝ≥0,
      Continuous a.W ∧ a.generated ∧ clock σ = 0 ∧
      ContinuousOn clock (Icc σ (protectionEnd U f T p σ 1)) ∧
      StrictMonoOn clock (Icc σ (protectionEnd U f T p σ 1)) ∧
      a.life = (clock (protectionEnd U f T p σ 1) : ℝ≥0∞) ∧
      ∀ t ∈ Icc σ (protectionEnd U f T p σ 1),
        T.chart (pt (a.η (clock t))) = p.run t ∧
        (a.segment (clock t)).map T.chart = p.part σ t

theorem U6_loewnerGrowth_withPrimeLift_of : U6_loewnerGrowth_withPrimeLift := by
  intro V U f T p σ hfit hlift
  let e := protectionEnd U f T p σ 1
  obtain ⟨γ, hγ, hmap⟩ := hlift
  obtain ⟨c, a, hW, hgen, hcont, hlife, htrace⟩ := finite_stage γ (e - σ) hγ
  let clock : ℝ → ℝ≥0 := fun t => c.nn (t - σ)
  have hmem : MapsTo (fun t => t - σ) (Icc σ e) (Icc 0 (e - σ)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 σ⟩
  have he : ∀ s ∈ Icc 0 (e - σ),
      T.chart (pt (a.η (c.nn s))) = p.run (σ + s) := by
    intro s hs
    rw [htrace s hs]
    exact hmap s hs
  refine ⟨a, clock, hW, hgen, by simp [clock],
    c.continuousOn_nn.comp (continuous_id.sub continuous_const).continuousOn hmem,
    ?_, hlife, ?_⟩
  · intro s hs t ht hst
    exact c.strictMonoOn_nn (hmem hs) (hmem ht) (sub_lt_sub_right hst σ)
  · intro t ht
    refine ⟨?_, ?_⟩
    · simpa [clock] using he (t - σ) (hmem ht)
    · have hp := clocked_portion c a hgen hcont hlife T.chart
        (fits_readable hfit).1.1.2 p σ he (hmem ht)
      simpa [clock] using hp

/-- The original statement with the geometric prime-coordinate premise inserted.
Its existing non-boundary premise and every clause of its conclusion are retained.
The stronger theorem above does not need the redundant physical-domain premise. -/
def U6_loewnerGrowth_repaired : Prop :=
  ∀ (V U : Window) (f : SphereMap) (T : ProtectionCode)
    (p : DirectedPortion) (σ : ℝ), T.Fits V U f p σ →
    ProtectedPrimeLift T p σ (protectionEnd U f T p σ 1) →
    (∀ s t, σ ≤ s → s < t → t ≤ protectionEnd U f T p σ 1 →
      ∃ u ∈ Ioo s t, p.run u ∈ onSphere T.domain) →
    ∃ a : Stage, ∃ clock : ℝ → ℝ≥0,
      Continuous a.W ∧ a.generated ∧ clock σ = 0 ∧
      ContinuousOn clock (Icc σ (protectionEnd U f T p σ 1)) ∧
      StrictMonoOn clock (Icc σ (protectionEnd U f T p σ 1)) ∧
      a.life = (clock (protectionEnd U f T p σ 1) : ℝ≥0∞) ∧
      ∀ t ∈ Icc σ (protectionEnd U f T p σ 1),
        T.chart (pt (a.η (clock t))) = p.run t ∧
        (a.segment (clock t)).map T.chart = p.part σ t

theorem U6_loewnerGrowth_repaired_of : U6_loewnerGrowth_repaired := by
  intro V U f T p σ hfit hlift _
  exact U6_loewnerGrowth_withPrimeLift_of V U f T p σ hfit hlift

#print axioms U6_loewnerGrowth_withPrimeLift_of
#print axioms U6_loewnerGrowth_repaired_of
end CriticalFK.P225
