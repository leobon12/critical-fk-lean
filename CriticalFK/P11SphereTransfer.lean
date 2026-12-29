import CriticalFK.P11ConeTransfer
import CriticalFK.P11SphereRule

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P11
open MoT.Pf.S23_I1r MoT.Pf.S17_N4 MoT.SRO3 MoT.S06O2

/-- Properties stable under continuous additions and invertible charts pass
from the normalized pinned GFF to every prescribed-area ordinary sphere. -/
theorem maxZero_property {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (P : PlaneField → Prop)
    (hadd : ∀ {h}, P h → ∀ {u : ℂ → ℝ}, Continuous u → P (h + regular ⊤ u))
    (hchart : ∀ {h}, P h → ∀ {τ σ : ℂ → ℂ}, Conf τ ⊤ ⊤ → Continuous σ →
      (∀ z, σ (τ z) = z) → (∀ z, τ (σ z) = z) → P (chg γ ⊤ τ h))
    (hbase : ∀ᵐ k ∂(gaussField ⊤ K).map nrm, P k) :
    ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)), P h := by
  have hcone := cone_property hγ P hchart
    (lastZero_property hγ P hadd (rooted_property hγ P hadd hchart hbase))
  have hraw : ∀ᵐ h ∂maxZeroC γ (coneDrift γ (4 - γ ^ 2)), P h := by
    have hc : ∀ᵐ p ∂fieldSample ⊤ latC,
        P (radField γ (firstHit 1 (coneDrift γ (4 - γ ^ 2)) p.1) p.2) :=
      ae_of_ae_map (aemeasurable_firstHit latC γ zero_le_one _) hcone
    apply MoT.S15O3.ae_map_law (MoT.S04C3.aem_zero latC γ zero_le_one _)
    filter_upwards [hc, ae_good_sample latC] with p hp hb
    change P (radField γ (fun x => 0 + hat 1 (coneDrift γ (4 - γ ^ 2)) p.1 x) p.2)
    simp only [zero_add]
    rw [maxField_eq_cone_add hb]
    exact hadd hp (continuous_radialDifference hb _)
  exact hraw

/-- Transfer the same event to every prescribed-area ordinary sphere. -/
theorem sphere_property {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (P : PlaneField → Prop)
    (hadd : ∀ {h}, P h → ∀ {u : ℂ → ℝ}, Continuous u → P (h + regular ⊤ u))
    (hchart : ∀ {h}, P h → ∀ {τ σ : ℂ → ℂ}, Conf τ ⊤ ⊤ → Continuous σ →
      (∀ z, σ (τ z) = z) → (∀ z, τ (σ z) = z) → P (chg γ ⊤ τ h))
    (hbase : ∀ᵐ k ∂(gaussField ⊤ K).map nrm, P k) (A : ℝ) :
    ∀ᵐ h ∂sphereAt γ (4 - γ ^ 2) A, P h := by
  apply withSize_ae (MoT.S04C3.meas_sphere γ)
  filter_upwards [maxZero_property hγ P hadd hchart hbase] with h hh
  intro c
  exact hadd hh (continuous_const : Continuous fun _ : ℂ => c)

end CriticalFK.P11
