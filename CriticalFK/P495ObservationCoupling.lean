import CriticalFK.P495ColoredArea

/-! P495: lifting transport of two observations and retaining a discrete side. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

theorem couple_observations {X Y Z : Type}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [PseudoMetricSpace Z] [TopologicalSpace.SeparableSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [StandardBorelSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : X → Z} (hf : Measurable f) {g : Y → Z} (hg : Measurable g)
    {ε : ℝ} (hε : 0 < ε) (h : levyProkhorovEDist (μ.map f) (ν.map g) < ENNReal.ofReal ε) :
    ∃ Q : Measure (X × Y), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧
      Q.map Prod.snd = ν ∧ Q {p | 3 * ε ≤ dist (f p.1) (g p.2)} ≤ ENNReal.ofReal (4 * ε) := by
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  obtain ⟨R, hR, hr₀, hr₁, hb⟩ := couple_observation μ (ν.map g) hf hε h
  obtain ⟨Q, hQ, hq₀, hq₁, hq⟩ := lift_right hg hr₁.symm
  refine ⟨Q, hQ, hq₀.trans hr₀, hq₁, ?_⟩
  have hm : MeasurableSet {p : X × Z | 3 * ε ≤ dist (f p.1) p.2} :=
    measurableSet_le measurable_const ((hf.comp measurable_fst).dist measurable_snd)
  have he := congrArg (fun m : Measure (X × Z) => m {p | 3 * ε ≤ dist (f p.1) p.2}) hq
  rw [Measure.map_apply (measurable_id.prodMap hg) hm] at he
  change Q {p | 3 * ε ≤ dist (f p.1) (g p.2)} = _ at he
  exact he ▸ hb

section Colored
variable {X Y : Type} [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

def colorNear (ε : ℝ) (S : Set Y) (f g : X → Y) (p : X × Y) : Prop :=
  (f p.1 ∈ S ↔ p.2 ∈ S) ∧ dist (splitMap S f g p.1) p.2 < ε

theorem colorNear_measurable [SecondCountableTopology Y] (ε : ℝ) {S : Set Y} (hS : MeasurableSet S)
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {p | colorNear ε S f g p} := by
  have h₀ : MeasurableSet {p : X × Y | f p.1 ∈ S} := (hf.comp measurable_fst) hS
  have h₁ : MeasurableSet {p : X × Y | p.2 ∈ S} := measurable_snd hS
  have hiff : MeasurableSet {p : X × Y | f p.1 ∈ S ↔ p.2 ∈ S} := by
    have he : {p : X × Y | f p.1 ∈ S ↔ p.2 ∈ S} =
        ({p | f p.1 ∈ S} ∩ {p | p.2 ∈ S}) ∪
          ({p | f p.1 ∈ S}ᶜ ∩ {p | p.2 ∈ S}ᶜ) := by ext p; simp; tauto
    rw [he]
    exact (h₀.inter h₁).union (h₀.compl.inter h₁.compl)
  exact hiff.inter (measurableSet_lt
    (((splitMap_measurable hS hf hg).comp measurable_fst).dist measurable_snd) measurable_const)

theorem colorNear_of_colored_dist {S : Set Y} {f g : X → Y} {p : X × Y}
    {ε : ℝ} (hε : ε ≤ 1)
    (h : dist (coloredSplit S f g p.1) (coloredTarget S p.2) < ε) :
    colorNear ε S f g p := by
  have hd₀ : dist (splitMap S f g p.1) p.2 < ε :=
    (le_max_left _ _).trans_lt h
  have hd₁ : dist (areaColor S (f p.1)) (areaColor S p.2) < ε :=
    (le_max_right _ _).trans_lt h
  refine ⟨?_, hd₀⟩
  by_cases h₀ : f p.1 ∈ S <;> by_cases h₁ : p.2 ∈ S
  · exact iff_of_true h₀ h₁
  · simp only [areaColor, h₀, h₁, ↓reduceIte, dist_zero_left, Real.norm_eq_abs, abs_one] at hd₁
    exact (not_lt_of_ge hε hd₁).elim
  · simp only [areaColor, h₀, h₁, ↓reduceIte, dist_zero_right, Real.norm_eq_abs, abs_one] at hd₁
    exact (not_lt_of_ge hε hd₁).elim
  · exact iff_of_false h₀ h₁

theorem colored_area_coupling [StandardBorelSpace X] [StandardBorelSpace Y]
    [TopologicalSpace.SeparableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {S T : Set Y} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hcover : S ∪ T = univ) (hnull : ν (S ∩ T) = 0)
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (hsame : ∀ x, f x ∈ S ↔ g x ∈ S) {ε : ℝ} (hε : 0 < ε) (he : 9 * ε ≤ 1)
    (h₀ : ∀ A, IsClosed A → μ.map f (A ∩ S) ≤ ν (Metric.thickening ε A ∩ S) + ENNReal.ofReal ε)
    (h₁ : ∀ A, IsClosed A → μ.map g (A ∩ T) ≤ ν (Metric.thickening ε A ∩ T) + ENNReal.ofReal ε) :
    ∃ Q : Measure (X × Y), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧
      Q.map Prod.snd = ν ∧ Q {p | ¬ colorNear (9 * ε) S f g p} ≤ ENNReal.ofReal (12 * ε) := by
  have hcs := coloredSplit_measurable hS hf hg
  have hct := coloredTarget_measurable hS
  have : IsProbabilityMeasure (μ.map (coloredSplit S f g)) :=
    (Measure.isProbabilityMeasure_map_iff hcs.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map (coloredTarget S)) :=
    (Measure.isProbabilityMeasure_map_iff hct.aemeasurable).2 inferInstance
  have hb := coloredSplit_area hS hT hcover hnull hf hg hsame hε.le h₀ h₁
  have hlp : levyProkhorovEDist (μ.map (coloredSplit S f g)) (ν.map (coloredTarget S)) <
      ENNReal.ofReal (3 * ε) :=
    (levyProkhorov_le_of_closed (by positivity) hb).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  obtain ⟨Q, hQ, hq₀, hq₁, hbad⟩ := couple_observations μ ν hcs hct (by positivity : 0 < 3 * ε) hlp
  refine ⟨Q, hQ, hq₀, hq₁, ?_⟩
  have hsub : {p | ¬ colorNear (9 * ε) S f g p} ⊆
      {p | 3 * (3 * ε) ≤ dist (coloredSplit S f g p.1) (coloredTarget S p.2)} := by
    intro p hp
    change 3 * (3 * ε) ≤ _
    by_contra hh
    apply hp
    apply colorNear_of_colored_dist he
    have := lt_of_not_ge hh
    linarith
  exact (measure_mono hsub).trans (by convert hbad using 1 <;> congr 1 <;> ring)

end Colored
#print axioms couple_observations
#print axioms colored_area_coupling
end CriticalFK.P495
