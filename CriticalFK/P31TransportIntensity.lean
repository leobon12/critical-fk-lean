import CriticalFK.P31HalfTransport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem transport_levyMeasure {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool) :
    (levyMeasure c 1 false).map (transportSize r skew) = levyMeasure c r skew := by
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hf := measurable_transportSize (r : ℝ) skew
  have hp : (halfMeasure c 1).map (transportSize r skew) =
      halfMeasure (c * positiveWeight skew r) r := by
    rw [Measure.map_congr (show transportSize (r : ℝ) skew =ᵐ[halfMeasure c 1]
        (fun x => (positiveWeight skew r * x / r) ^ (1 / (r : ℝ))) by
      filter_upwards [half_ae_pos c 1] with x hx
      simp [transportSize, hx])]
    exact half_powerTransport hc (positiveWeight_pos skew r) hr
  have hn : ((halfMeasure c 1).map (fun x => -x)).map (transportSize r skew) =
      (halfMeasure c r).map (fun x => -x) := by
    rw [Measure.map_map hf measurable_neg]
    have he : (transportSize (r : ℝ) skew ∘ fun x => -x) =ᵐ[halfMeasure c 1]
        (fun x => -((x / r) ^ (1 / (r : ℝ)))) := by
      filter_upwards [half_ae_pos c 1] with x hx
      simp [Function.comp_def, transportSize, not_lt.mpr (neg_nonpos.mpr hx.le)]
    rw [Measure.map_congr he]
    have h := half_powerTransport hc zero_lt_one hr
    simp only [mul_one, one_mul] at h
    rw [← h, Measure.map_map measurable_neg (by fun_prop)]
    rfl
  rw [levyMeasure_split c 1 false, positiveWeight_false, mul_one,
    Measure.map_add _ _ hf, hp, hn, ← levyMeasure_split]

theorem transport_intensity {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool) :
    (intensity c 1 false).map (fun z => (z.1, transportSize r skew z.2)) =
      intensity c r skew := by
  change (MoT.Lev.leb.prod (levyMeasure c 1 false)).map
    (Prod.map id (transportSize r skew)) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_transportSize _ _),
    Measure.map_id, transport_levyMeasure hc]
  rfl

theorem transport_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P) :
    MoT.Lev.IsPoisson (fun ω => transportAtoms r skew (N ω)) (intensity c r skew) P := by
  have h := MoT.POIA.isPoisson_map hN
    (measurable_fst.prodMk ((measurable_transportSize r skew).comp measurable_snd))
  simp only [Function.comp_def] at h
  rwa [transport_intensity hc] at h

end CriticalFK.P31
