import CriticalFK.P53Circle
import CriticalFK.P42Certificate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 Lib.N76_1Fin Lib.N76_1CirclePatch

def CircleCeiling {U : Window} (h : Fld U) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∃ C : ℝ,
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      quantumCircle h z ε - 2 * Real.log (1 / ε) ≤ C

theorem average_small {U : Window} {u : ℂ → ℝ}
    (hu : ContinuousOn u (points U)) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ points U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K, |Real.circleAverage u z ε - u z| ≤ η := by
  obtain ⟨δ, hδ, hb⟩ := avg_small hu hK hKU hη
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with ε hp he
  exact hb ε ⟨hp, he⟩

theorem circleGood_add {U : Window} {h : Fld U} (H : CircleGood h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    CircleGood (h + regular U u) := by
  apply RawTo.circleGood (q := fun p => quantumCircle h p.1 p.2 +
    Real.circleAverage u p.1 p.2)
  refine ⟨H.2.add (avg_cont hu), fun z r hz => ?_⟩
  obtain ⟨ρ, hrρ, hρ⟩ := exists_larger hz
  have ht := tendsto_average hu hz.1 hrρ hρ
  convert (H.1 z r hz).add ht using 1
  funext n
  rw [← MoT.S03A2.reg_apply hu]
  rfl

theorem circleCeiling_add {U : Window} {h : Fld U}
    (H : CirclePatch h (points U)) (HC : CircleCeiling h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    CircleCeiling (h + regular U u) := by
  intro K hK hKU
  obtain ⟨C, hC⟩ := HC K hK hKU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
  refine ⟨C + M + 1, ?_⟩
  filter_upwards [hC, P42.circle_add H hu hK hKU,
    average_small hu hK hKU (by norm_num : (0 : ℝ) < 1)] with ε he hadd hav z hz
  rw [hadd z hz]
  have h1 := he z hz
  have h2 := (le_abs_self _).trans (hav z hz)
  have h3 := (le_abs_self (u z)).trans (hM z hz)
  linarith

theorem disk_circleCeiling (H : U2_1_Ceiling) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ h ∂diskLaw z r, CircleCeiling h := by
  obtain ⟨K, hK, hKU, -, -, -, hcover⟩ :=
    Lib.N76_1VagueCertificate.exists_compact_cover (diskWindow z r).isOpen
  have he : ∀ n, ∀ᵐ h ∂diskLaw z r, ∃ C : ℝ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K n,
        quantumCircle h x ε - 2 * Real.log (1 / ε) ≤ C := by
    intro n
    obtain ⟨δ, hδ, -, hc, -⟩ := H z r hr (K n) (hK n) (hKU n)
    filter_upwards [hc] with h ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hδ.1).filter_mono nhdsWithin_le_nhds] with ε hp he
    exact fun x hx => hC x hx ε ⟨hp, he⟩
  filter_upwards [ae_all_iff.2 he] with h hh A hA hAU
  obtain ⟨n, hn⟩ := hcover A hAU hA
  obtain ⟨C, hC⟩ := hh n
  exact ⟨C, hC.mono fun ε he x hx => he x (hn hx)⟩

#print axioms disk_circleCeiling
end CriticalFK.P52
