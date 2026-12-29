import CriticalFK.P495MarkCoupling

/-! P495: keeping the side label in the area transport. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

section Colored
variable {X Y : Type} [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

def areaColor (S : Set Y) (y : Y) : ℝ := if y ∈ S then 0 else 1

def coloredSplit (S : Set Y) (f g : X → Y) (x : X) : Y × ℝ :=
  (splitMap S f g x, areaColor S (f x))

def coloredTarget (S : Set Y) (y : Y) : Y × ℝ := (y, areaColor S y)

theorem areaColor_measurable {S : Set Y} (hS : MeasurableSet S) :
    Measurable (areaColor S) := Measurable.ite hS measurable_const measurable_const

theorem coloredSplit_measurable {S : Set Y} (hS : MeasurableSet S)
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (coloredSplit S f g) :=
  (splitMap_measurable hS hf hg).prodMk ((areaColor_measurable hS).comp hf)

theorem coloredTarget_measurable {S : Set Y} (hS : MeasurableSet S) :
    Measurable (coloredTarget S) := measurable_id.prodMk (areaColor_measurable hS)

theorem thickening_slice {A : Set (Y × ℝ)} {y : Y} {b ε : ℝ}
    (hy : y ∈ Metric.thickening ε ((fun y : Y => (y, b)) ⁻¹' A)) :
    (y, b) ∈ Metric.thickening ε A := by
  obtain ⟨z, hz, hd⟩ := Metric.mem_thickening_iff.1 hy
  refine Metric.mem_thickening_iff.2 ⟨(z, b), hz, ?_⟩
  simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hd

theorem coloredSplit_area {μ : Measure X} {ν : Measure Y} {S T : Set Y}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hcover : S ∪ T = univ)
    (hnull : ν (S ∩ T) = 0) {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g)
    (hsame : ∀ x, f x ∈ S ↔ g x ∈ S)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₀ : ∀ A, IsClosed A → μ.map f (A ∩ S) ≤ ν (Metric.thickening ε A ∩ S) + ENNReal.ofReal ε)
    (h₁ : ∀ A, IsClosed A → μ.map g (A ∩ T) ≤ ν (Metric.thickening ε A ∩ T) + ENNReal.ofReal ε) :
    ∀ A, IsClosed A → μ.map (coloredSplit S f g) A ≤
      (ν.map (coloredTarget S)) (Metric.thickening (2 * ε) A) + ENNReal.ofReal (2 * ε) := by
  intro A hA
  let A₀ := (fun y : Y => (y, (0 : ℝ))) ⁻¹' A
  let A₁ := (fun y : Y => (y, (1 : ℝ))) ⁻¹' A
  have ha₀ : IsClosed A₀ := hA.preimage (continuous_id.prodMk continuous_const)
  have ha₁ : IsClosed A₁ := hA.preimage (continuous_id.prodMk continuous_const)
  have hsub : coloredSplit S f g ⁻¹' A ⊆ f ⁻¹' (A₀ ∩ S) ∪ g ⁻¹' (A₁ ∩ T) := by
    intro x hx
    change coloredSplit S f g x ∈ A at hx
    by_cases hxS : f x ∈ S
    · refine Or.inl ⟨?_, hxS⟩
      change (f x, (0 : ℝ)) ∈ A
      simpa only [coloredSplit, splitMap, areaColor, hxS, ↓reduceIte] using hx
    · refine Or.inr ⟨?_, ?_⟩
      · change (g x, (1 : ℝ)) ∈ A
        simpa only [coloredSplit, splitMap, areaColor, hxS, ↓reduceIte] using hx
      · have hu : g x ∈ S ∪ T := hcover.symm ▸ mem_univ _
        exact hu.resolve_left (fun h => hxS ((hsame x).2 h))
  let B₀ := Metric.thickening ε A₀ ∩ S
  let B₁ := Metric.thickening ε A₁ ∩ T
  have hsum : ν B₀ + ν B₁ = ν (B₀ ∪ B₁) := by
    have hn : ν (B₀ ∩ B₁) = 0 :=
      measure_mono_null (t := S ∩ T) (fun _ h => ⟨h.1.2, h.2.2⟩) hnull
    have hh := measure_union_add_inter (μ := ν) (t := B₁) B₀
      (Metric.isOpen_thickening.measurableSet.inter hT)
    simpa only [hn, add_zero] using hh.symm
  have htar : ν (B₀ ∪ B₁) ≤
      ν (coloredTarget S ⁻¹' Metric.thickening ε A) := by
    apply measure_mono_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hby
    rcases hby with hby | hby
    · have hc : coloredTarget S y = (y, (0 : ℝ)) := by
        simp only [coloredTarget, areaColor, hby.2, ↓reduceIte]
      change coloredTarget S y ∈ Metric.thickening ε A
      rw [hc]
      exact thickening_slice hby.1
    · have hys : y ∉ S := fun h => hy ⟨h, hby.2⟩
      have hc : coloredTarget S y = (y, (1 : ℝ)) := by
        simp only [coloredTarget, areaColor, hys, ↓reduceIte]
      change coloredTarget S y ∈ Metric.thickening ε A
      rw [hc]
      exact thickening_slice hby.1
  rw [Measure.map_apply (coloredSplit_measurable hS hf hg) hA.measurableSet]
  calc
    _ ≤ μ (f ⁻¹' (A₀ ∩ S)) + μ (g ⁻¹' (A₁ ∩ T)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ.map f (A₀ ∩ S) + μ.map g (A₁ ∩ T) := by
      rw [Measure.map_apply hf (ha₀.measurableSet.inter hS),
        Measure.map_apply hg (ha₁.measurableSet.inter hT)]
    _ ≤ (ν B₀ + ENNReal.ofReal ε) + (ν B₁ + ENNReal.ofReal ε) :=
      add_le_add (h₀ A₀ ha₀) (h₁ A₁ ha₁)
    _ = ν (B₀ ∪ B₁) + ENNReal.ofReal (2 * ε) := by
      rw [add_add_add_comm, hsum, ← ENNReal.ofReal_add hε hε]
      congr 2
      ring
    _ ≤ ν (coloredTarget S ⁻¹' Metric.thickening ε A) + ENNReal.ofReal (2 * ε) :=
      add_le_add htar le_rfl
    _ ≤ _ := by
      rw [Measure.map_apply (coloredTarget_measurable hS) Metric.isOpen_thickening.measurableSet]
      exact add_le_add (measure_mono (preimage_mono (Metric.thickening_mono (by linarith) A))) le_rfl

end Colored
#print axioms coloredSplit_area
end CriticalFK.P495
