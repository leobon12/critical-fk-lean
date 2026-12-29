import CriticalFK.P1704Chart

/-! P1704: three points with the law of the placed area give independent area marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1704
open I01

/-- Three points with the law of the placed area give independent area marks. -/
theorem newMarks_law (z : PalmSample) (H : ST1.FlagSphere (mapOf z).val ≃ₜ ST1.Sphere) {T : ℝ → ST1.Sphere} (hT : Measurable T)
    (h : unif.map T = (ST1.area (mapOf z).val).map H) :
    (Measure.pi fun _ : Fin 3 => unif).map (fun u => newMarks z fun i => chartOf z (H.symm (T (u i)))) =
        ST1.markMeasure (mapOf z).val ∧
      ∀ᵐ u ∂(Measure.pi fun _ : Fin 3 => unif), Function.Injective fun i => chartOf z (H.symm (T (u i))) := by
  let S : ℝ → ST1.FlagSphere (mapOf z).val := fun t => H.symm (T t)
  have hS : Measurable S := H.symm.continuous.measurable.comp hT
  have hSl : unif.map S = ST1.area (mapOf z).val := by
    have : unif.map S = (unif.map T).map H.symm := (Measure.map_map H.symm.continuous.measurable hT).symm
    rw [this, h, Measure.map_map H.symm.continuous.measurable H.continuous.measurable]
    simp
  have hl : (Measure.pi fun _ : Fin 3 => unif).map (fun u i => S (u i)) = ST1.markProduct (mapOf z).val := by
    have := Measure.pi_map_pi (μ := fun _ : Fin 3 => unif) (f := fun _ => S) fun _ => hS.aemeasurable
    rw [this, hSl]; rfl
  have hSm : Measurable fun (u : Fin 3 → ℝ) i => S (u i) := measurable_pi_iff.2 fun i => hS.comp (measurable_pi_apply i)
  have hinj : ∀ᵐ u ∂(Measure.pi fun _ : Fin 3 => unif), Function.Injective fun i => S (u i) := by
    have := P191.markProduct_distinct (mapOf z).val
    rw [← hl] at this
    exact ae_of_ae_map hSm.aemeasurable this
  have hv : ∀ᵐ u ∂(Measure.pi fun _ : Fin 3 => unif), ∀ i, (newMarks z fun i => chartOf z (S (u i))).val i = S (u i) := by
    filter_upwards [hinj] with u hu i
    exact (newMarks_val z ((chartOf z).injective.comp hu) i).trans ((chartOf z).symm_apply_apply _)
  refine ⟨?_,hinj.mono fun u hu => (chartOf z).injective.comp hu⟩
  have hm : Measurable fun u : Fin 3 → ℝ => newMarks z fun i => chartOf z (S (u i)) :=
    (newAt_measurable (mapOf z)).comp (measurable_const.prodMk (measurable_pi_iff.2 fun i =>
      (chartOf z).continuous.measurable.comp (hS.comp (measurable_pi_apply i))))
  have he : MeasurableEmbedding (Subtype.val : Marks z → Fin 3 → ST1.FlagSphere (mapOf z).val) :=
    MeasurableEmbedding.subtype_coe (P191.markTriple_measurableSet _)
  refine he.map_injective ?_
  rw [Measure.map_map measurable_subtype_coe hm, P266.markMeasure_map, ← hl]
  exact Measure.map_congr (hv.mono fun u hu => funext hu)

end CriticalFK.P1704
#print axioms CriticalFK.P1704.newMarks_law
