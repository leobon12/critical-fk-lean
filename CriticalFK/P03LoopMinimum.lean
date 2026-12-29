import CriticalFK.P03LoopReparam
import PositiveQMetric.S11.SimpleArc

/-! Length minimization in a closed, reparametrization-invariant class of curves.
The endpoints may vary; this form applies to essential closed loops. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem exists_length_minimizer_in_compact_class
    {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    (E : Set C(I, X)) (hE : IsClosed E)
    (hpos : ∀ c ∈ E, 0 < eVariationOn c univ)
    (hrep : ∀ c d : C(I, X), ∀ θ : C(I, I), θ 0 = 0 → θ 1 = 1 →
      (∀ t, d (θ t) = c t) → c ∈ E → d ∈ E)
    (c : C(I, X)) (hc : c ∈ E) (hcK : range c ⊆ K)
    (hcfin : eVariationOn c univ < ∞) :
    ∃ d : C(I, X), d ∈ E ∧ range d ⊆ K ∧
      eVariationOn d univ ≤ eVariationOn c univ ∧
      ∀ q ∈ E, range q ⊆ K → eVariationOn d univ ≤ eVariationOn q univ := by
  let L : ℝ≥0 := (eVariationOn c univ).toNNReal
  let A : Set C(I, X) := {q | (∀ t, q t ∈ K) ∧
    ∀ s t, dist (q s) (q t) ≤ L * dist s t}
  have hlim : Tendsto (fun r : ℝ => (L : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (L : ℝ))).mul
        (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have hA : IsCompact A := PositiveQMetric.Appendix.isCompact_curveCodes hK _ hlim
  have hreparam (q : C(I, X)) (hq : q ∈ E) (hqK : range q ⊆ K)
      (hqle : eVariationOn q univ ≤ eVariationOn c univ) :
      ∃ d : C(I, X), d ∈ A ∩ E ∧ eVariationOn d univ = eVariationOn q univ := by
    let p : Path (q 0) (q 1) := ⟨q, rfl, rfl⟩
    have hplen : pathLength p = eVariationOn q univ :=
      PositiveQMetric.pathLength_eq_variation_univ p
    obtain ⟨d, hdlen, hdr, hdlip, θ, hθ0, hθ1, hθ⟩ :=
      exists_lipschitz_reparam p (hplen ▸ hpos q hq)
        (hplen ▸ hqle.trans_lt hcfin)
    have hdlip' : LipschitzWith L d := hdlip.weaken
      (ENNReal.toNNReal_mono hcfin.ne (hplen ▸ hqle))
    refine ⟨d.toContinuousMap, ⟨⟨fun t => hqK (hdr (mem_range_self t)),
      fun s t => hdlip'.dist_le_mul s t⟩, hrep q d.toContinuousMap θ hθ0 hθ1 hθ hq⟩, ?_⟩
    exact (PositiveQMetric.pathLength_eq_variation_univ d).symm.trans
      (hdlen.trans hplen)
  obtain ⟨c', hc', hlen⟩ := hreparam c hc hcK le_rfl
  let F : C(I, X) → ℝ≥0∞ := fun q => eVariationOn q univ
  have hF : LowerSemicontinuous F := by
    intro q a ha
    exact eVariationOn.lowerSemicontinuous_aux
      (fun t _ => (continuous_eval_const t).continuousAt.tendsto) ha
  obtain ⟨d, hd, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    ⟨c', hc'⟩ (hA.inter_right hE) (hF.lowerSemicontinuousOn _)
  have hdc : eVariationOn d univ ≤ eVariationOn c univ := (hmin hc').trans_eq hlen
  refine ⟨d, hd.2, ?_, hdc, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hd.1.1 t
  · intro q hq hqK
    by_cases hqle : eVariationOn q univ ≤ eVariationOn c univ
    · obtain ⟨q', hq', he⟩ := hreparam q hq hqK hqle
      exact (hmin hq').trans_eq he
    · exact hdc.trans (le_of_not_ge hqle)

end CriticalFK.P03
