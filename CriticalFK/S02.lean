import CriticalFK.S02StatementsAssembly
import CriticalFK.S02DefinitionTests
import CriticalFK.S02ExistingProofs
import CriticalFK.S02StatementsAnnuliRepaired
import CriticalFK.S02StatementsSignedAlgebra

/-! S02 assembly. Every analytic/probabilistic input remains a named proposition.
These short theorems only select a total definition, combine conclusions, or
specialize a general statement. They do not assert any unfinished input. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

theorem U2_6_metric_input_of (h₁ : CriticalMetricExists) (h₂ : CriticalTopology)
    (h₃ : CriticalLogModulus) (h₄ : ReferenceSimilarity) (h₅ : ReferenceAllConstants) :
    U2_6_metric_input := ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem L2_10_of (hac : LocalACBridge) (hex : LocalVersionExists)
    (hsim : LocalSimilarityVersions) : L2_10 := by
  refine ⟨hac, ?_⟩
  intro ξ D hD
  have hM : P02.LocalMetricSystem ξ D (localMetric ξ D) :=
    Classical.epsilon_spec (hex ξ D hD)
  exact ⟨hM, hsim ξ D hD _ hM⟩

theorem E2_6_of (ha : E2_6_analytic) (hf : E2_6_fields) (hm : E2_6_metric) : E2_6 :=
  ⟨ha, hf, hm⟩

theorem D2_11_definition : D2_11 := by
  intro U d e δ C p r
  rfl

theorem L2_12_of (hG : GFF (gffLaw annulusA (fun _ => 0)) id (fun _ => 0))
    (h : OneAnnulusEstimate) : L2_12 := ⟨hG.1, hG, h⟩

theorem L2_12_repaired_of
    (hG : GFF (gffLaw annulusA (fun _ => 0)) id (fun _ => 0))
    (h : OneAnnulusEstimate_repaired) : L2_12_repaired := ⟨hG.1, hG, h⟩

theorem E2_7_of (hd : E2_7_decomposition) (ht : E2_7_tail) : E2_7 := ⟨hd, ht⟩

theorem L2_13_of (h : CountableAnnulusSuccess) : L2_13 := by
  intro ξ D hD Ω _ P _ U V f hfield hac K hK hKU Λ δ hΛ hδ
  obtain ⟨C, hC, hgood⟩ := h ξ D hD P U V f hfield hac
    (fun _ => K) (fun _ => δ) (fun _ => ⟨hK, hKU, hδ⟩) Λ hΛ
  refine ⟨C 0, hC 0, ?_, ?_⟩
  · exact hgood.mono (fun ω hω => (hω 0).1)
  · exact hgood.mono (fun ω hω => (hω 0).2)

theorem P2_14_of (hlocal : L2_10) (hcov : ConformalCovarianceOfLocalVersions) : P2_14 := by
  intro ξ D hD
  exact hcov ξ D hD _ (hlocal.2 ξ D hD).1

theorem C2_15_of (hd : C2_15_detours) (hm : C2_15_sample_measurable)
    (hc : C2_15_sample_covariance) : C2_15 := ⟨hd, hm, hc⟩

theorem P2_16_of (hr : P2_16_realization) (hu : P2_16_unique_length) : P2_16 := ⟨hr, hu⟩

theorem R2_17_of (h : OrbitEssentialSelection) : R2_17 := by
  intro ξ D hD
  obtain ⟨F, hF, G, hG, hGO, hAE, hact⟩ := h ξ D hD
  let F' : OrbitState → OrbitOutput := fun x => if x ∈ G then F x else (0, 0)
  refine ⟨F', ?_, G, hG, hGO, ?_, ?_, ?_⟩
  · exact hF.piecewise hG measurable_const
  · exact hAE.mono (fun s hs => ⟨hs.1, by simp [F', hs.1, hs.2]⟩)
  · intro x hx
    simp [F', hx]
  · intro f hf
    refine ⟨(hact f hf).1, ?_⟩
    intro x hx
    have hfx := ((hact f hf).1 x).2 hx
    simpa only [F', if_pos hx, if_pos hfx] using (hact f hf).2 x hx

theorem L2_18_of (hi : L2_18_integrability) (hv : L2_18_variation)
    (hb : L2_18_Borel) (hc : L2_18_compact) : L2_18 := ⟨hi, hv, hb, hc⟩

theorem U2_9_CLE_of (hl : CLE4SphereLaw) (hp : CLE4Product) (hr : CLE4RandomMap) :
    U2_9_CLE := ⟨hl, hp, hr⟩

/-- The actual upstream propositions are used, rather than assuming T1.1 or a
CriticalSphereLaw structure. L2.18 is an optional stronger testing conclusion;
P2.9 already supplies the literal theorem's locally weak derivative statement. -/
theorem T1_1_of (h6 : S01.P2_6) (h9 : S01.P2_9) (hi : U2_6_metric_input)
    (hm : P2_16) (hcle : U2_9_CLE) : T1_1 := by
  rcases h6 with ⟨hsetup, _, _, _, _, hconv, huniq, hresample⟩
  rcases h9 with ⟨_, harea, _, hnondegenerate, _⟩
  have hLaw : ST2.CriticalSphereLaw ST2.Pcrit :=
    { subcritical_setup := hsetup
      convergence := hconv
      unique_limit := huniq
      nondegenerate := hnondegenerate
      area := ⟨ST2.criticalArea, harea⟩
      resampling := hresample
      critical_metric_exists := hi.1
      metric := fun ξ D hD => ⟨ST2.criticalMetric D, hm.1 ξ D hD⟩ }
  exact ⟨⟨hLaw, fun P hP => huniq P hP.convergence⟩, hcle⟩

end CriticalFK.S02
