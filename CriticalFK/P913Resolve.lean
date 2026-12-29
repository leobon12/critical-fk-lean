import CriticalFK.P913Area
import CriticalFK.P658Near
import CriticalFK.P492Resolve
import CriticalFK.P492AreaScale
import CriticalFK.P481Cap

/-! P913: resolution of a fine generation of the fan in the supplied frame. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P913
open S48
open P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- The deterministic resolution at one good sample. -/
theorem resolvesAt_of (h : SampleGood Φ z)
    (hm : ∀ ε > 0, {a | ε ≤ Metric.diam (Φ.view z a '' Metric.closedBall 0 1)}.Finite) : ResolvesAt Φ z := by
  intro d ε hε
  have hη : 0 < ε / 8 := by positivity
  obtain ⟨D, hD, hfine⟩ := fine_of_mesh h hm d hη
  obtain ⟨J, hJ⟩ := finite_mass h D hη
  obtain ⟨B, hB, hlab⟩ := label_bound J
  obtain ⟨N, hN⟩ := eventually_atTop.1 (P492.ring_area_tendsto.eventually (eventually_lt_nhds hη))
  have hq : 0 < ε / 8 / (J.card + 1) := by positivity
  let δ := min (ε / 8) (min (ε / 8 / (J.card + 1)) (1 / B))
  have hδ : 0 < δ := lt_min hη (lt_min hq (by positivity))
  have h1 : δ ≤ ε / 8 := min_le_left _ _
  have h2 : δ ≤ ε / 8 / (J.card + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : B ≤ 1 / δ := by
    rw [le_div_iff₀ hδ, mul_comm, ← le_div_iff₀ hB]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨D, hD, δ, hδ, N, fun x hx F _ hs hc => ⟨?_, ?_, callersNear_mono hδ (by linarith) hD hc⟩⟩
  · refine P492.spatial_resolve hδ.le hη.le (by linarith) ?_ hs
    rintro _ ⟨a, ha, rfl⟩ _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact hfine a ha u hu v hv
  · exact area_resolved P481.CapSphere_of h hη hδ h1 (by linarith) hfine J hJ h2
      (fun a ha i hi => (hlab a ha i hi).trans_le h3) F (hN _ hx) hc

/-- The resolution uses the mesh only. -/
theorem resolution (hmesh : S48.FanMesh) : Resolution := by
  intro Ω Z _ _ _ _ T Φ hΦ _ _
  filter_upwards [sampleGood_ae hΦ, hmesh Ω Z T Φ hΦ] with z h1 h2
  exact resolvesAt_of h1 h2

#print axioms resolution
end CriticalFK.P913
