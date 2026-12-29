import CriticalFK.P124Version
import CriticalFK.S06StatementsProxyLocal

/-! P124, end: `S06.D4_6_proxy_repaired`, without hypotheses. -/

noncomputable section
open Set Filter Topology MeasureTheory LQGMetric IGBlueprint
open scoped ENNReal
namespace CriticalFK.P124
open CriticalFK.S06

/-- For every parameter in `(0,2)`: the normalized strong metric exists, with its local versions. -/
theorem exists_normalized {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∃ D : DistC → ContMetric, IsStrongLQGMetric γ D ∧ LFPPLimit γ D ∧ ∃ F, LocalVersionFor D F := by
  obtain ⟨D, hD, h⟩ := theorem12_existence_measurable γ hγ hγ2
  have h' : LFPPLimit γ D := fun P _ h' hh => (h P h' hh).2
  exact ⟨D, hD, h', exists_localVersion hγ hγ2 hD h'⟩

/-- **The normalized proxy.** -/
theorem normalizedProxy : NormalizedProxy proxy := by
  have h : ∃ D, NormalizedProxy D := by
    obtain ⟨D, h1, h2, -⟩ := exists_normalized gamma0_spec.1 gamma0_spec.2.1
    exact ⟨D, h1, h2⟩
  rw [proxy_eq_selected h]
  exact h.choose_spec

/-- **Its local versions.** -/
theorem exists_local : ∃ F, LocalVersion F :=
  exists_localVersion gamma0_spec.1 gamma0_spec.2.1 normalizedProxy.1 normalizedProxy.2

theorem localProxy_version : LocalVersion localProxy := localProxy_spec exists_local

/-- **D4.6-proxy.** -/
theorem D4_6_proxy_repaired_of : CriticalFK.S06.D4_6_proxy_repaired :=
  ⟨normalizedProxy, ⟨gamma0_spec.1, gamma0_spec.2.1⟩, rfl, rfl, gamma0_spec.2.2.1, gamma0_spec.2.2.2,
    exists_local, localProxy_version⟩

end CriticalFK.P124
