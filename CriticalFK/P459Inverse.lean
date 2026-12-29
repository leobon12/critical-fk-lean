import CriticalFK.S42Statements
import CriticalFK.F04StandardBorel
import CriticalFK.P163Projective

/-! # P459, part 5: a measurable inverse on Borel sets (Lusin-Souslin) and transfer of a law -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

theorem separated_of_standard (X : Type) [MeasurableSpace X] [StandardBorelSpace X] : MeasurableSpace.CountablySeparated X :=
  inferInstance

/-- The space of all lengths of both sides is countably separated. -/
theorem nests_separated : MeasurableSpace.CountablySeparated (((S07.Side → ℝ) × ℝ) × (S07.Side → Nest)) := by
  have : StandardBorelSpace (Option (ℝ × (ℝ × ℝ))) := inferInstance
  have : StandardBorelSpace Nest := inferInstanceAs (StandardBorelSpace (List ℕ → Option (ℝ × (ℝ × ℝ))))
  have a : StandardBorelSpace (S07.Side → Nest) := inferInstance
  have b : StandardBorelSpace ((S07.Side → ℝ) × ℝ) := inferInstance
  have c : StandardBorelSpace (((S07.Side → ℝ) × ℝ) × (S07.Side → Nest)) := inferInstance
  exact separated_of_standard _

/-- **Transfer.** If `D` and `R` have the same law up to a factor, and `R` is injective on a set `E` of full measure, then a sample of
`D` gives a sample `U` of `ν` with `R U = D`, `U ∈ E`. -/
theorem exists_transfer {X W Ω : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace W]
    [MeasurableSpace.CountablySeparated W] [MeasurableSpace Ω] {ν : Measure X} {J : Measure Ω} {R : X → W} {D : Ω → W}
    (hR : AEMeasurable R ν) (hD : AEMeasurable D J) {k : ℝ≥0∞} (h : J.map D = k • ν.map R)
    {E : Set X} (hE : ∀ᵐ x ∂ν, x ∈ E) (hi : InjOn R E) :
    ∃ U : Ω → X, AEMeasurable U J ∧ J.map U = k • ν ∧ ∀ᵐ ω ∂J, U ω ∈ E ∧ R (U ω) = D ω := by
  have h1 : ∀ᵐ x ∂ν, x ∈ E ∧ R x = hR.mk R x := hE.and hR.ae_eq_mk
  obtain ⟨A, hA, hAm, hA0⟩ : ∃ A ⊆ {x | x ∈ E ∧ R x = hR.mk R x}, MeasurableSet A ∧ ν Aᶜ = 0 := by
    refine ⟨(toMeasurable ν {x | x ∈ E ∧ R x = hR.mk R x}ᶜ)ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · exact compl_subset_comm.1 (subset_toMeasurable _ _)
    · rw [compl_compl, measure_toMeasurable]; exact h1
  have hinj : InjOn (hR.mk R) A := fun x hx y hy hxy =>
    hi (hA hx).1 (hA hy).1 ((hA hx).2.trans (hxy.trans (hA hy).2.symm))
  let r : A → W := fun x => hR.mk R x
  have : StandardBorelSpace A := hAm.standardBorel
  have hr : MeasurableEmbedding r :=
    Measurable.measurableEmbedding (hR.measurable_mk.comp measurable_subtype_coe) (injOn_iff_injective.1 hinj)
  let x₀ : X := Classical.arbitrary X
  let inv : W → X := Function.extend r (fun x => (x : X)) fun _ => x₀
  have hinv : Measurable inv := hr.measurable_extend measurable_subtype_coe measurable_const
  have hinv_eq : ∀ x ∈ A, inv (hR.mk R x) = x := fun x hx => hr.injective.extend_apply _ _ (⟨x, hx⟩ : A)
  have hran : MeasurableSet (range r) := hr.measurableSet_range
  have hAae : ∀ᵐ x ∂ν, x ∈ A := hA0
  refine ⟨fun ω => inv (D ω), hinv.comp_aemeasurable hD, ?_, ?_⟩
  · rw [show (fun ω => inv (D ω)) = inv ∘ D from rfl, ← AEMeasurable.map_map_of_aemeasurable hinv.aemeasurable hD, h,
      Measure.map_smul _ hinv.aemeasurable, AEMeasurable.map_map_of_aemeasurable hinv.aemeasurable hR]
    congr 1
    have : inv ∘ R =ᵐ[ν] id := by
      filter_upwards [hAae] with x hx
      show inv (R x) = x
      rw [(hA hx).2, hinv_eq x hx]
    rw [Measure.map_congr this, Measure.map_id]
  · have h2 : ∀ᵐ w ∂J.map D, w ∈ range r := by
      rw [h]
      refine Measure.ae_smul_measure ?_ k
      refine (ae_map_iff hR hran).2 ?_
      filter_upwards [hAae] with x hx
      exact ⟨⟨x, hx⟩, (hA hx).2.symm⟩
    filter_upwards [ae_of_ae_map hD h2] with ω hω
    obtain ⟨⟨x, hx⟩, hxw⟩ := hω
    have hxw' : hR.mk R x = D ω := hxw
    rw [← hxw', hinv_eq x hx]
    exact ⟨(hA hx).1, (hA hx).2⟩

end CriticalFK.P459
