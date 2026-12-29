import CriticalFK.P38FieldCoupling

/-! Joint observations under the field coupling. Marginals of the complete
samples are retained; agreement is transferred only under an explicit local
readout identity. All exceptional probabilities are accounted for. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203

theorem coupled_joint_disagreement_le {X Y Z A : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (Q : Measure (X × Y)) (μ : Measure X) (ν : Measure Y)
    (hQ₁ : Q.map Prod.fst = μ) (hQ₂ : Q.map Prod.snd = ν)
    (f : X → Z) (g : Y → Z) (a : X → A) (b : Y → A)
    {G : Set X} {H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hlocal : ∀ x ∈ G, ∀ y ∈ H, f x = g y → a x = b y) :
    Q {p | (f p.1, a p.1) ≠ (g p.2, b p.2)} ≤
      Q {p | f p.1 ≠ g p.2} + μ Gᶜ + ν Hᶜ := by
  have hs : {p : X × Y | (f p.1, a p.1) ≠ (g p.2, b p.2)} ⊆
      ({p | f p.1 ≠ g p.2} ∪ Prod.fst ⁻¹' Gᶜ) ∪ Prod.snd ⁻¹' Hᶜ := by
    intro p hp
    by_cases hf : f p.1 = g p.2
    · by_cases hx : p.1 ∈ G
      · by_cases hy : p.2 ∈ H
        · exact (hp (Prod.ext hf (hlocal p.1 hx p.2 hy hf))).elim
        · exact Or.inr hy
      · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl hf)
  have h₁ : Q (Prod.fst ⁻¹' Gᶜ) = μ Gᶜ := by
    rw [← hQ₁, Measure.map_apply measurable_fst hG.compl]
  have h₂ : Q (Prod.snd ⁻¹' Hᶜ) = ν Hᶜ := by
    rw [← hQ₂, Measure.map_apply measurable_snd hH.compl]
  calc
    _ ≤ Q (({p | f p.1 ≠ g p.2} ∪ Prod.fst ⁻¹' Gᶜ) ∪ Prod.snd ⁻¹' Hᶜ) :=
      measure_mono hs
    _ ≤ (Q {p | f p.1 ≠ g p.2} + Q (Prod.fst ⁻¹' Gᶜ)) +
        Q (Prod.snd ⁻¹' Hᶜ) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ = _ := by rw [h₁, h₂]

/-- The graph marginals certify that the decorations are coupled with
their own original fields, not sampled from unrelated loop marginals. -/
theorem decorate_coupling {X Y A B : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
    (Q : ProbabilityMeasure (X × Y)) (μ : Measure X) (ν : Measure Y)
    (hQ₁ : (Q : Measure (X × Y)).map Prod.fst = μ)
    (hQ₂ : (Q : Measure (X × Y)).map Prod.snd = ν)
    {a : X → A} {b : Y → B} (ha : Measurable a) (hb : Measurable b) :
    ∃ P : ProbabilityMeasure ((X × A) × (Y × B)),
      (P : Measure ((X × A) × (Y × B))).map Prod.fst =
        μ.map (fun x => (x, a x)) ∧
      (P : Measure ((X × A) × (Y × B))).map Prod.snd =
        ν.map (fun y => (y, b y)) ∧
      (P : Measure ((X × A) × (Y × B))) =
        (Q : Measure (X × Y)).map (fun p => ((p.1, a p.1), (p.2, b p.2))) := by
  let d (p : X × Y) := ((p.1, a p.1), (p.2, b p.2))
  have hd : Measurable d :=
    (measurable_fst.prodMk (ha.comp measurable_fst)).prodMk
      (measurable_snd.prodMk (hb.comp measurable_snd))
  refine ⟨Q.map d, ?_, ?_, rfl⟩
  · change ((Q : Measure (X × Y)).map d).map Prod.fst = _
    rw [Measure.map_map measurable_fst hd, ← hQ₁]
    exact (Measure.map_map
      (show Measurable (fun x => (x, a x)) from measurable_id.prodMk ha)
      measurable_fst).symm
  · change ((Q : Measure (X × Y)).map d).map Prod.snd = _
    rw [Measure.map_map measurable_snd hd, ← hQ₂]
    exact (Measure.map_map
      (show Measurable (fun y => (y, b y)) from measurable_id.prodMk hb)
      measurable_snd).symm

theorem exists_joint_local_coupling {X Y Z A : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → Z} {g : Y → Z} (hf : Measurable f) (hg : Measurable g)
    (a : X → A) (b : Y → A)
    {G : Set X} {H : Set Y} (hG : MeasurableSet G) (hH : MeasurableSet H)
    (hlocal : ∀ x ∈ G, ∀ y ∈ H, f x = g y → a x = b y) :
    ∃ Q : ProbabilityMeasure (X × Y),
      (Q : Measure (X × Y)).map Prod.fst = μ ∧
      (Q : Measure (X × Y)).map Prod.snd = ν ∧
      (Q : Measure (X × Y)) {p | (f p.1, a p.1) ≠ (g p.2, b p.2)} ≤
        ENNReal.ofReal (tv (μ.map f) (ν.map g)) + μ Gᶜ + ν Hᶜ := by
  obtain ⟨Q, h₁, h₂, h₃⟩ := P38.exists_coupling_local_eq μ ν hf hg
  refine ⟨Q, h₁, h₂, ?_⟩
  exact (coupled_joint_disagreement_le (Q : Measure (X × Y)) μ ν h₁ h₂
    f g a b hG hH hlocal).trans (add_le_add (add_le_add h₃ le_rfl) le_rfl)

end CriticalFK.P203
