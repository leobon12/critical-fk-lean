import CriticalFK.P1307Fresh
import CriticalFK.P1307Mean
import CriticalFK.P1171Plan

/-! P1307: the piece `Gap4` of the plan of P1171: passage from the counted identities to almost
every fixed outer wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1307
open S10 P801 P1171

theorem Gap4_of : CriticalFK.P1171.Gap4 := by
  intro Λ hσ M hMk hM t N hN E hE hle e he hf hm
  have hv : ∀ᵐ V ∂Λ.map Prod.snd, V.Valid := by
    filter_upwards [ae_marked M hM hle] with V hV
    obtain ⟨y, hy⟩ := hV.exists
    exact hy.1 ▸ hy.2.1
  let ν := Λ.map Prod.snd
  let B₀ : Set S10.Wall := (toMeasurable ν {V | ¬ V.Valid})ᶜ
  have hB₀ : MeasurableSet B₀ := (measurableSet_toMeasurable _ _).compl
  have hBv : ∀ V ∈ B₀, V.Valid := fun V hV => by
    by_contra h
    exact hV (subset_toMeasurable _ _ h)
  have hBa : ∀ᵐ V ∂ν, V ∈ B₀ := by
    rw [ae_iff]
    simp only [B₀, mem_compl_iff, not_not, ofPred_mem_eq, measure_toMeasurable]
    exact ae_iff.1 hv
  filter_upwards [hBa, ae_all_iff.2 fun n => fresh_one M hM hN hE hB₀ hBv hf n,
    mean_all M hM hN hE hle he hm] with V hV h1 h2
  exact ⟨fun n hn => h1 n hV hn, h2⟩

#print axioms Gap4_of

end CriticalFK.P1307
