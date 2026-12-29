import CriticalFK.F13Ambient
import CriticalFK.F13Weak

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- Every admissible ambient metric has a compact carrier. -/
theorem Ambient.compactSpace [CompactSpace X] [CompactSpace Y] (a : Ambient X Y) :
    @CompactSpace (X ⊕ Y) a.metric.toUniformSpace.toTopologicalSpace := by
  letI := a.metric
  letI : TopologicalSpace (X ⊕ Y) := a.metric.toUniformSpace.toTopologicalSpace
  refine ⟨?_⟩
  have h : Set.univ = Set.range (Sum.inl : X → X ⊕ Y) ∪ Set.range Sum.inr := by
    ext p
    cases p <;> simp
  rw [h]
  exact (isCompact_range a.left.continuous).union (isCompact_range a.right.continuous)

/-- Moving points a uniformly bounded distance changes Prokhorov distance
by at most that bound, for any finite mass. -/
theorem prokhorov_map_dist_le {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Ω)
    {f g : Ω → Z} (hf : Measurable f) (hg : Measurable g)
    {r : ℝ} (h : ∀ x, dist (f x) (g x) ≤ r) :
    levyProkhorovEDist (μ.map f) (μ.map g) ≤ ENNReal.ofReal r := by
  apply ParameterizedWalk.levyProkhorovEDist_map_le_of_coupling hf.aemeasurable hg.aemeasurable
  have he : {x | ENNReal.ofReal r < edist (f x) (g x)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    change ENNReal.ofReal r < edist (f x) (g x) at hx
    rw [edist_dist] at hx
    exact (not_lt_of_ge (ENNReal.ofReal_le_ofReal (h x))) hx
  rw [he, measure_empty]
  exact bot_le

/-- The disjoint-union infimum is bounded by the cost of any common embedding.
The auxiliary positive height separates overlapping images. -/
theorem ghpEDist_le_common [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    (μ : Measure X) (ν : Measure Y) {f : X → Z} {g : Y → Z}
    (hf : Isometry f) (hg : Isometry g) :
    ghpEDist μ ν ≤ max (hausdorffEDist (range f) (range g))
      (levyProkhorovEDist (μ.map f) (ν.map g)) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  let r : ℝ := δ
  have hr : 0 < r := hδ
  have er : ENNReal.ofReal r = (δ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  let j : Z → Z × ℝ := fun z => (z, 0)
  let k : Z → Z × ℝ := fun z => (z, r)
  have hj : Isometry j := Isometry.of_dist_eq fun x y => by simp [j, Prod.dist_eq]
  have hk : Isometry k := Isometry.of_dist_eq fun x y => by simp [k, Prod.dist_eq]
  let t : X ⊕ Y → Z × ℝ := Sum.elim (j ∘ f) (k ∘ g)
  have ht : Function.Injective t := by
    intro x y h
    cases x with
    | inl x => cases y with
      | inl y => exact congrArg Sum.inl (hf.injective (congrArg Prod.fst h))
      | inr y =>
        have hh : (0 : ℝ) = r := congrArg Prod.snd h
        exact (hr.ne' hh.symm).elim
    | inr x => cases y with
      | inl y =>
        have hh : r = (0 : ℝ) := congrArg Prod.snd h
        exact (hr.ne' hh).elim
      | inr y => exact congrArg Sum.inr (hg.injective (congrArg Prod.fst h))
  let m := MetricSpace.induced t ht inferInstance
  letI : MetricSpace (X ⊕ Y) := m
  letI : TopologicalSpace (X ⊕ Y) := m.toUniformSpace.toTopologicalSpace
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  have htiso : Isometry t := MetricSpace.isometry_induced t ht
  have hl : Isometry (Sum.inl : X → X ⊕ Y) :=
    Isometry.of_dist_eq fun x y => (hj.comp hf).dist_eq x y
  have hrr : Isometry (Sum.inr : Y → X ⊕ Y) :=
    Isometry.of_dist_eq fun x y => (hk.comp hg).dist_eq x y
  let a : Ambient X Y := ⟨m, hl, hrr⟩
  letI : CompactSpace (X ⊕ Y) := a.compactSpace
  have hmove : ∀ z, dist (j z) (k z) ≤ r := by
    intro z
    simp [j, k, Prod.dist_eq, Real.dist_eq, abs_of_nonneg hr.le, hr.le]
  have hH : hausdorffEDist (range (j ∘ f)) (range (k ∘ g)) ≤
      hausdorffEDist (range f) (range g) + (δ : ℝ≥0∞) := by
    have hh : hausdorffEDist (range (j ∘ g)) (range (k ∘ g)) ≤ (δ : ℝ≥0∞) := by
      apply hausdorffEDist_le_of_mem_edist
      · rintro _ ⟨y, rfl⟩
        exact ⟨k (g y), ⟨y, rfl⟩, by rw [← er, edist_dist]; exact ENNReal.ofReal_le_ofReal (hmove _)⟩
      · rintro _ ⟨y, rfl⟩
        exact ⟨j (g y), ⟨y, rfl⟩, by rw [edist_comm, ← er, edist_dist]; exact ENNReal.ofReal_le_ofReal (hmove _)⟩
    calc
      _ ≤ hausdorffEDist (range (j ∘ f)) (range (j ∘ g)) + δ :=
        hausdorffEDist_triangle.trans (add_le_add le_rfl hh)
      _ = _ := by rw [range_comp j f, range_comp j g, hausdorffEDist_image hj]
  have hP : levyProkhorovEDist (μ.map (j ∘ f)) (ν.map (k ∘ g)) ≤
      levyProkhorovEDist (μ.map f) (ν.map g) + (δ : ℝ≥0∞) := by
    have hm := prokhorov_map_dist_le ν (hj.comp hg).continuous.measurable
      (hk.comp hg).continuous.measurable (fun y => hmove (g y))
    rw [er] at hm
    have hc := GMCTilings.Limit.levyProkhorovEDist_map_le_of_lipschitz
      hj.continuous.measurable (fun x y => (hj x y).le) (μ.map f) (ν.map g)
    rw [Measure.map_map hj.continuous.measurable hf.continuous.measurable,
      Measure.map_map hj.continuous.measurable hg.continuous.measurable] at hc
    exact (levyProkhorovEDist_triangle _ (ν.map (j ∘ g)) _).trans (add_le_add hc hm)
  apply (iInf_le (fun b : Ambient X Y => b.cost μ ν) a).trans
  change max (hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr))
    (levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr)) ≤ _
  have htH := hausdorffEDist_image htiso
    (s := range (Sum.inl : X → X ⊕ Y)) (t := range (Sum.inr : Y → X ⊕ Y))
  rw [← range_comp, ← range_comp] at htH
  have htP := prokhorov_map_isometry htiso (μ.map Sum.inl) (ν.map Sum.inr)
  rw [Measure.map_map htiso.continuous.measurable hl.continuous.measurable,
    Measure.map_map htiso.continuous.measurable hrr.continuous.measurable] at htP
  rw [← htH, ← htP]
  exact max_le (hH.trans (add_le_add (le_max_left _ _) le_rfl))
    (hP.trans (add_le_add (le_max_right _ _) le_rfl))

end CriticalFK.F13
