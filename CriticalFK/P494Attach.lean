import CriticalFK.P494Couple

/-! P494: two samples, each drawn last in its own law, are attached to a common base. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494

/-- The base has the smaller of the two densities on a good set. -/
theorem attach_two {E A B C Ω : Type} [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace Ω]
    [StandardBorelSpace C] [Nonempty C] [StandardBorelSpace Ω] [Nonempty Ω]
    {Λ : Measure E} {fA : E → A} {fB : E → B} (hA : Measurable fA) (hB : Measurable fB) {HA : Measure (A × C)} {HB : Measure (B × Ω)}
    [IsFiniteMeasure HA] [IsFiniteMeasure HB] {g₁ : A → ℝ≥0∞} {g₂ : B → ℝ≥0∞} (m₁ : Measurable g₁) (m₂ : Measurable g₂) {S : Set B} (hS : MeasurableSet S)
    (h₁ : (Λ.map fA).withDensity g₁ = HA.map Prod.fst) (h₂ : ((Λ.map fB).restrict S).withDensity g₂ = (HB.map Prod.fst).restrict S)
    {G : Set E} (hG : G ⊆ fB ⁻¹' S) :
    ∃ R : Measure ((E × C) × Ω), IsFiniteMeasure R ∧ R.map (fun z => z.1.1) = (Λ.restrict G).withDensity (fun x => min (g₁ (fA x)) (g₂ (fB x))) ∧
      R.map (fun z => (fA z.1.1, z.1.2)) ≤ HA ∧ R.map (fun z => (fB z.1.1, z.2)) ≤ HB := by
  set R₀ := (Λ.restrict G).withDensity (fun x => min (g₁ (fA x)) (g₂ (fB x))) with hR₀
  have a1 : R₀.map fA ≤ HA.map Prod.fst := by
    rw [← h₁, ← map_withDensity_comp hA m₁]
    exact Measure.map_mono ((withDensity_mono (ae_of_all _ fun x => min_le_left _ _)).trans
      (withDensity_mono_measure' Measure.restrict_le_self _)) hA
  have a2 : R₀.map fB ≤ HB.map Prod.fst := by
    refine le_trans ?_ (Measure.restrict_le_self (s := S))
    rw [← h₂, Measure.restrict_map hB hS, ← map_withDensity_comp hB m₂]
    exact Measure.map_mono ((withDensity_mono (ae_of_all _ fun x => min_le_right _ _)).trans
      (withDensity_mono_measure' (Measure.restrict_mono hG le_rfl) _)) hB
  have f0 : IsFiniteMeasure R₀ := ⟨by
    rw [← map_mass hA]
    exact (a1 univ).trans_lt (measure_lt_top _ _)⟩
  obtain ⟨R₁, f1, b1, b2⟩ := attach hA a1
  have a3 : R₁.map (fun z => fB z.1) ≤ HB.map Prod.fst := by
    have e : R₁.map (fun z => fB z.1) = (R₁.map Prod.fst).map fB := (Measure.map_map hB measurable_fst).symm
    rw [e, b1]; exact a2
  obtain ⟨R₂, f2, c1, c2⟩ := attach (hB.comp measurable_fst) a3
  refine ⟨R₂, f2, ?_, ?_, c2⟩
  · have e : R₂.map (fun z => z.1.1) = (R₂.map Prod.fst).map Prod.fst := (Measure.map_map measurable_fst measurable_fst).symm
    rw [e, c1, b1]
  · have m : Measurable fun z : E × C => (fA z.1, z.2) := (hA.comp measurable_fst).prodMk measurable_snd
    have e : R₂.map (fun z => (fA z.1.1, z.1.2)) = (R₂.map Prod.fst).map (fun z => (fA z.1, z.2)) := (Measure.map_map m measurable_fst).symm
    rw [e, c1]; exact b2

/-- The mass which is lost: off the good set, and by the difference of the densities. -/
theorem lost_mass {E : Type} [MeasurableSpace E] {Λ : Measure E} {g₁ g₂ : E → ℝ≥0∞} {G : Set E} (hG : MeasurableSet G) {η e : ℝ≥0∞}
    (h : ∀ᵐ x ∂Λ.restrict G, g₁ x ≤ g₂ x + η) (he : ∫⁻ x in Gᶜ, g₁ x ∂Λ ≤ e) :
    ∫⁻ x, g₁ x ∂Λ ≤ ((Λ.restrict G).withDensity fun x => min (g₁ x) (g₂ x)) univ + (η * Λ univ + e) := by
  rw [← lintegral_add_compl _ hG, withDensity_apply _ .univ, Measure.restrict_univ, ← add_assoc]
  refine add_le_add ((min_mass h).trans ?_) he
  gcongr
  exact Measure.restrict_le_self

end CriticalFK.P494
