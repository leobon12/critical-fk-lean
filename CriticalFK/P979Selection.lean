import CriticalFK.P931Plan

/-! Countable partition assembly for selected independent fields. -/
noncomputable section
open Set Function MeasureTheory
namespace CriticalFK.P979

theorem sum_fibers {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]
    [Countable K] [MeasurableSingletonClass K] (μ : Measure X)
    {k : X → K} (hk : Measurable k) :
    Measure.sum (fun t => μ.restrict (k ⁻¹' {t})) = μ := by
  have hd : Pairwise (Disjoint on fun t => k ⁻¹' {t}) := by
    intro i j hij
    exact disjoint_left.2 fun x hi hj => hij (hi.symm.trans hj)
  have hu : (⋃ t, k ⁻¹' {t}) = univ := by ext x; simp
  rw [← Measure.restrict_iUnion hd (fun t => hk (measurableSet_singleton t)),
    hu, Measure.restrict_univ]

theorem selection_partition
    {X Y B H K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace H] [MeasurableSpace K]
    [Countable K] [MeasurableSingletonClass K]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure H) [SFinite ν]
    {f : X → B × H} (hf : AEMeasurable f μ)
    {g : X → Y} (hg : Measurable g) {b : Y → B} (hb : Measurable b)
    {k : Y → K} (hk : Measurable k)
    (he : ∀ᵐ x ∂μ, (f x).1 = b (g x))
    (hl : ∀ t, let σ := μ.restrict ((k ∘ g) ⁻¹' {t})
      σ.map (fun x => (g x, (f x).2)) = (σ.map g).prod ν) :
    μ.map f = (μ.map (fun x => (f x).1)).prod ν := by
  let σ := fun t => μ.restrict ((k ∘ g) ⁻¹' {t})
  have hs : Measure.sum σ = μ := sum_fibers μ (hk.comp hg)
  have hj : AEMeasurable (fun x => (g x, (f x).2)) μ := hg.aemeasurable.prodMk hf.snd
  have hsum : μ.map (fun x => (g x, (f x).2)) = (μ.map g).prod ν := by
    calc
      μ.map (fun x => (g x, (f x).2)) =
          Measure.sum (fun t => (σ t).map (fun x => (g x, (f x).2))) := by
        rw [← Measure.map_sum (hs.symm ▸ hj), hs]
      _ = Measure.sum (fun t => ((σ t).map g).prod ν) := by
        congr 1; funext t; exact hl t
      _ = (Measure.sum (fun t => (σ t).map g)).prod ν :=
        (Measure.prod_sum_left _ _).symm
      _ = (μ.map g).prod ν := by rw [← Measure.map_sum hg.aemeasurable, hs]
  have hmap : Measurable (Prod.map b (id : H → H)) := hb.prodMap measurable_id
  calc
    μ.map f = μ.map (fun x => (b (g x), (f x).2)) :=
      Measure.map_congr (he.mono fun x hx => Prod.ext hx rfl)
    _ = (μ.map (fun x => (g x, (f x).2))).map (Prod.map b id) :=
      (AEMeasurable.map_map_of_aemeasurable hmap.aemeasurable hj).symm
    _ = ((μ.map g).prod ν).map (Prod.map b id) := by rw [hsum]
    _ = ((μ.map g).map b).prod ν := by
      rw [← Measure.map_prod_map _ _ hb measurable_id, Measure.map_id]
    _ = (μ.map (fun x => (f x).1)).prod ν := by
      rw [Measure.map_map hb hg]
      congr 1
      exact Measure.map_congr (he.mono fun x hx => hx.symm)

end CriticalFK.P979
