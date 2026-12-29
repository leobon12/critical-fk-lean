import CriticalFK.P1429Integral
import CriticalFK.P1429Limit

/-! The local limit of the whole completion stage (`P1298.Gap4`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1429
open I01 P1298

theorem nuisance_limit (h1 : P1298.Gap1) (h2 : P1298.Gap2) (h3 : P1298.Gap3)
    (c : FiniteChartCode) (hc : c.Separable) : NuisanceLimit c := by
  intro m
  obtain ⟨κ, hκ'⟩ := h1 m
  have hκ : IsSweepLimit m κ := hκ'
  obtain ⟨B, P₀, hB0, hB⟩ := layer_bound h2 m
  set n := c.key.schema.sweeps with hn
  let D : ℝ := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hBD : ENNReal.ofReal B ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  obtain ⟨ν, hν0, hνc, hν⟩ := h3 (Free c) c.firsts (rowCount c) (rowMap c) (freeMap c)
    (freeMap_range c hc)
  have hνf : ∀ y, IsFiniteMeasure (ν y) := fun y => (hνc (fun _ => y) y tendsto_const_nhds).2.1
  have hQ : ∀ u, sweepKernel c hκ u univ ≤ ENNReal.ofReal (D ^ n) := by
    intro u
    have : ∀ i, IsFiniteMeasure (limitLayer c κ u.2 i) := fun i =>
      (limitLayer_weak hκ (fun _ => u.2) u.2 tendsto_const_nhds i).2.1
    exact pi_bound _ hD0 (limitLayer_mass hD
      (fun ζ => (limit_bound hκ hB hB0 ζ).trans hBD) u.2)
  have hQf : IsFiniteKernel (sweepKernel c hκ) := ⟨⟨_, ENNReal.ofReal_lt_top, hQ⟩⟩
  let K : RowNumbers c → Measure (NuisanceRecord c) := fun y =>
    (ν (flatReal c y) ⊗ₘ sweepKernel c hκ).map (join c)
  have hjm : Measurable (join c) := (join_continuous c).measurable
  have hKf : ∀ y, IsFiniteMeasure (K y) := fun y => inferInstance
  have hA : ∀ g : NuisanceRecord c →ᵇ ℝ, ∀ x, |g x| ≤ ‖g‖ := fun g x => g.norm_coe_le_norm x
  have hKi : ∀ y (g : NuisanceRecord c →ᵇ ℝ),
      ∫ r, g r ∂K y = ∫ u, limitMean hκ g u ∂ν (flatReal c y) := by
    intro y g
    rw [integral_map hjm.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    exact Measure.integral_compProd (bdd_int _ (pulled c g))
  refine ⟨K, fun y => ?_, fun y y₀ hy => ⟨fun j => hKf _, hKf _, fun g => ?_⟩,
    fun P a y hP1 hP ha hd hy => ⟨fun j => scaled_finite c m (hP1 j) (a j), hKf _, fun g => ?_⟩⟩
  · rw [Measure.map_apply hjm MeasurableSet.univ, preimage_univ,
      Measure.compProd_apply MeasurableSet.univ]
    simp only [preimage_univ]
    intro h0
    rw [lintegral_eq_zero_iff ((sweepKernel c hκ).measurable_coe MeasurableSet.univ)] at h0
    refine hν0 (flatReal c y) (measure_mono_null (fun u _ => ?_) h0)
    exact sweepKernel_ne hκ u
  · simp only [hKi]
    let G : Coord c →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (limitMean hκ g)
      (limitMean_continuous hκ g) (‖g‖ * D ^ n) fun u =>
        mean_bound _ _ (norm_nonneg _) (by positivity) (fun s => hA g _) (hQ u)
    exact (hνc _ _ (((flatReal_continuous c).tendsto y₀).comp hy)).2.2 G
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.eventually_ge_atTop (max P₀ 2))
    have hge : ∀ j, max P₀ 2 ≤ P (j + N) := fun j => hN _ (Nat.le_add_left _ _)
    have hs := tendsto_add_atTop_nat N
    have hmass : ∀ j z, sweepLayer m (P (j + N)) z univ ≤ ENNReal.ofReal B := fun j z =>
      hB _ ((le_max_left _ _).trans (hge j)) ((le_max_right _ _).trans (hge j)) z
    have hlm : ∀ j Y i, layer c m (P (j + N)) Y i univ ≤ ENNReal.ofReal D := fun j Y i =>
      layer_mass _ hD (fun z => (hmass j z).trans hBD) Y i
    have hlf : ∀ j Y i, IsFiniteMeasure (layer c m (P (j + N)) Y i) := fun j Y i =>
      ⟨(hlm j Y i).trans_lt ENNReal.ofReal_lt_top⟩
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    rw [hKi]
    have h := hν (fun j => P (j + N)) (fun j => base c (a (j + N))) (flatReal c y)
      (fun j => sweepMean c m (P (j + N)) g) (limitMean hκ g) (‖g‖ * D ^ n)
      (fun j => hP1 _) (hP.comp hs) (fun j => base_range c hc _ (ha _))
      ((base_tendsto c P a y hP1 hP hd hy).comp hs) (limitMean_continuous hκ g)
      (fun j e Y => by
        have := hlf j Y
        exact mean_bound _ _ (norm_nonneg _) (by positivity) (fun s => hA g _)
          (pi_bound _ hD0 (hlm j Y)))
      (fun e Y u h1 h2 => layers_limit hκ g _ (fun j => hP1 _) (hP.comp hs) e Y u h1 h2)
    refine h.congr fun j => ?_
    rw [scaled_expand c m (hP1 _) _ (hlf j) g, scaleReal, finrank_ker]

theorem Gap4_of : CriticalFK.P1298.Gap4 := fun h1 h2 h3 c hc => nuisance_limit h1 h2 h3 c hc

end CriticalFK.P1429
