import CriticalFK.P495SideAssembly
import ParameterizedWalk.Coupling.ProkhorovCoupling

/-! P495: joining the area estimates without gluing the placements. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495

section Split
variable {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

def splitMap (S : Set Y) (f g : X → Y) : X → Y :=
  fun x => if f x ∈ S then f x else g x

theorem splitMap_measurable {S : Set Y} (hS : MeasurableSet S)
    {f g : X → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable (splitMap S f g) :=
  Measurable.ite (hf hS) hf hg

theorem splitMap_area {μ : Measure X} {ν : Measure Y} {S T : Set Y}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hcover : S ∪ T = univ)
    (hnull : ν (S ∩ T) = 0) {f g : X → Y}
    (hf : Measurable f) (hg : Measurable g)
    (hsame : ∀ x, f x ∈ S ↔ g x ∈ S)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h₀ : ∀ A, IsClosed A → μ.map f (A ∩ S) ≤ ν (Metric.thickening ε A ∩ S) + ENNReal.ofReal ε)
    (h₁ : ∀ A, IsClosed A → μ.map g (A ∩ T) ≤ ν (Metric.thickening ε A ∩ T) + ENNReal.ofReal ε) :
    ∀ A, IsClosed A → μ.map (splitMap S f g) A ≤
      ν (Metric.thickening (2 * ε) A) + ENNReal.ofReal (2 * ε) := by
  intro A hA
  have hsub : splitMap S f g ⁻¹' A ⊆ (f ⁻¹' (A ∩ S)) ∪ (g ⁻¹' (A ∩ T)) := by
    intro x hx
    change splitMap S f g x ∈ A at hx
    by_cases hxS : f x ∈ S
    · exact Or.inl ⟨by simpa only [splitMap, hxS, ↓reduceIte] using hx, hxS⟩
    · refine Or.inr ⟨by simpa only [splitMap, hxS, ↓reduceIte] using hx, ?_⟩
      have hu : g x ∈ S ∪ T := hcover.symm ▸ mem_univ _
      exact hu.resolve_left (fun h => hxS ((hsame x).2 h))
  have hsum : ν (Metric.thickening ε A ∩ S) + ν (Metric.thickening ε A ∩ T) =
      ν (Metric.thickening ε A) := by
    have hu : (Metric.thickening ε A ∩ S) ∪ (Metric.thickening ε A ∩ T) =
        Metric.thickening ε A := by rw [← inter_union_distrib_left, hcover, inter_univ]
    have hn : ν ((Metric.thickening ε A ∩ S) ∩ (Metric.thickening ε A ∩ T)) = 0 :=
      measure_mono_null (t := S ∩ T) (fun _ h => ⟨h.1.2, h.2.2⟩) hnull
    have hh := measure_union_add_inter (μ := ν) (t := Metric.thickening ε A ∩ T)
      (Metric.thickening ε A ∩ S)
      (Metric.isOpen_thickening.measurableSet.inter hT)
    rw [hu, hn, add_zero] at hh
    exact hh.symm
  rw [Measure.map_apply (splitMap_measurable hS hf hg) hA.measurableSet]
  calc
    _ ≤ μ (f ⁻¹' (A ∩ S)) + μ (g ⁻¹' (A ∩ T)) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = μ.map f (A ∩ S) + μ.map g (A ∩ T) := by
      rw [Measure.map_apply hf (hA.measurableSet.inter hS),
        Measure.map_apply hg (hA.measurableSet.inter hT)]
    _ ≤ (ν (Metric.thickening ε A ∩ S) + ENNReal.ofReal ε) +
        (ν (Metric.thickening ε A ∩ T) + ENNReal.ofReal ε) := add_le_add (h₀ A hA) (h₁ A hA)
    _ = ν (Metric.thickening ε A) + ENNReal.ofReal (2 * ε) := by
      rw [add_add_add_comm, hsum, ← ENNReal.ofReal_add hε hε]
      congr 2
      ring
    _ ≤ _ := add_le_add (measure_mono (Metric.thickening_mono (by linarith) A)) le_rfl

theorem splitMap_near {S T : Set Y} {f g : X → Y}
    (hsame : ∀ x, f x ∈ T ↔ g x ∈ T)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hseam : ∀ x, f x ∈ S → f x ∈ T → dist (f x) (g x) < ε)
    {x : X} {y : Y} (hxy : dist (splitMap S f g x) y < δ) :
    (f x ∈ S → dist (f x) y < ε + δ) ∧
      (g x ∈ T → dist (g x) y < ε + δ) := by
  constructor
  · intro hx
    have hh : dist (f x) y < δ := by simpa only [splitMap, hx, ↓reduceIte] using hxy
    linarith
  · intro ht
    by_cases hs : f x ∈ S
    · have hh : dist (f x) y < δ := by simpa only [splitMap, hs, ↓reduceIte] using hxy
      have hd := hseam x hs ((hsame x).2 ht)
      rw [dist_comm] at hd
      exact (dist_triangle _ _ _).trans_lt (add_lt_add hd hh)
    · have hh : dist (g x) y < δ := by simpa only [splitMap, hs, ↓reduceIte] using hxy
      linarith

theorem levyProkhorov_le_of_closed {μ ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ A, IsClosed A → μ A ≤ ν (Metric.thickening ε A) + ENNReal.ofReal ε) :
    levyProkhorovEDist μ ν ≤ ENNReal.ofReal ε := by
  apply levyProkhorovEDist_le_of_forall_le
  intro δ A hδ hδt hA
  have he : ε < δ.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hε hδt.ne).1 hδ
  calc
    μ A ≤ μ (closure A) := measure_mono subset_closure
    _ ≤ ν (Metric.thickening ε (closure A)) + ENNReal.ofReal ε := h _ isClosed_closure
    _ = ν (Metric.thickening ε A) + ENNReal.ofReal ε := by rw [Metric.thickening_closure]
    _ ≤ ν (Metric.thickening δ.toReal A) + δ :=
      add_le_add (measure_mono (Metric.thickening_mono he.le A)) hδ.le

end Split
#print axioms splitMap_area
#print axioms levyProkhorov_le_of_closed
#print axioms ParameterizedWalk.exists_coupling_of_levyProkhorovEDist_lt
end CriticalFK.P495
