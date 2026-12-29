import CriticalFK.P31BandSums
import CriticalFK.P31CompoundBernstein
import CriticalFK.P31MaximalLimits
import CriticalFK.P31SignedCompensation

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma measurable_compensatedSum (c r δ : ℝ) (skew : Bool) (t : ℝ≥0) :
    Measurable fun ν => compensatedSum c r skew ν δ t := by
  have hp := ((Measure.measurable_lintegral measurable_snd.ennreal_ofReal).comp
    (measurable_restrict_measure (measurableSet_Ioc.prod measurableSet_Ioi :
      MeasurableSet (Ioc 0 t ×ˢ Ioi δ)))).ennreal_toReal
  have hn := ((Measure.measurable_lintegral measurable_snd.neg.ennreal_ofReal).comp
    (measurable_restrict_measure (measurableSet_Ioc.prod measurableSet_Iio :
      MeasurableSet (Ioc 0 t ×ˢ Iio (-δ))))).ennreal_toReal
  exact (hp.sub hn).add_const _

lemma cadlag_compensatedSum {ν : Measure JumpSpace} (hgood : TailGood ν)
    (c r : ℝ) (skew : Bool) {δ : ℝ} (hδ : 0 < δ) :
    IsCadlag (compensatedSum c r skew ν δ) :=
  (cadlag_cutoffSum hgood hδ).add
    (show Continuous (fun t : ℝ≥0 => (t : ℝ) * cutoffDrift c r skew δ) by fun_prop).isCadlag

lemma band_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c r : ℝ} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (ε δ : ℝ) :
    MoT.Lev.IsPoisson (fun ω => (N ω).restrict (univ ×ˢ jumpBand ε δ))
      (MoT.Lev.leb.prod ((levyMeasure c r skew).restrict (jumpBand ε δ))) P := by
  simpa only [intensity, ← Measure.prod_restrict, Measure.restrict_univ] using
    MoT.POIA.isPoisson_restrict hN (A := univ ×ˢ jumpBand ε δ)
      (MeasurableSet.univ.prod (measurableSet_jumpBand ε δ))

theorem signed_small_maximal_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N)
    {δ : ℝ} (hδ : 0 < δ) {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    NullMeasurableSet {ω | ∃ t ≤ T, u < |signedLimit c r skew (N ω) t -
      compensatedSum c r skew (N ω) δ t|} P ∧
    P {ω | ∃ t ≤ T, u < |signedLimit c r skew (N ω) t -
      compensatedSum c r skew (N ω) δ t|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-u ^ 2 / (2 * (T * varianceRate c r skew δ + δ * u / 3)))) := by
  have hg := tail_good hc.le r skew hN
  have hcad : ∀ᵐ ω ∂P, IsCadlag (fun t => signedLimit c r skew (N ω) t -
      compensatedSum c r skew (N ω) δ t) := by
    filter_upwards [hg, signed_cadlag hN hm hc.le] with ω hgood hcad
    exact hcad.sub (cadlag_compensatedSum hgood c r skew hδ)
  refine ⟨cadlag_nullMeasurable_maximal
    (fun t => ((measurable_signedLimit c r skew t).comp hm).sub
      ((measurable_compensatedSum c r δ skew t).comp hm)) hcad hT u, ?_⟩
  obtain ⟨n₀, hn₀⟩ := (cutoff_tendsto.eventually (eventually_lt_nhds hδ)).exists
  let ε : ℕ → ℝ := fun n => cutoff (n + n₀)
  have hε : ∀ n, 0 < ε n := fun n => cutoff_pos _
  have hεδ : ∀ n, ε n ≤ δ := fun n =>
    (cutoff_antitone (Nat.le_add_left n₀ n)).trans hn₀.le
  let X : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω =>
    compound ((levyMeasure c r skew).restrict (jumpBand (ε n) δ)) (bandMark (ε n) δ)
      ((N ω).restrict (univ ×ˢ jumpBand (ε n) δ)) t
  have hlim : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun n => X n t ω) atTop
      (𝓝 (signedLimit c r skew (N ω) t - compensatedSum c r skew (N ω) δ t)) := by
    filter_upwards [hg, signed_compensated hN hm hc.le] with ω hgood hl t ht
    have he : (fun n => X n t ω) = fun n =>
        compensatedSum c r skew (N ω) (cutoff (n + n₀)) t -
          compensatedSum c r skew (N ω) δ t := by
      funext n
      exact compound_band_eq_sub hc.le r skew hgood (hε n) (hεδ n) t
    rw [he]
    exact (((hl T).tendsto_at ht).comp
      (tendsto_atTop_mono (fun n => Nat.le_add_right n n₀) tendsto_id)).sub_const _
  apply maximal_limit_bound hlim
  intro n
  letI := finite_jumpBand hc.le r skew (δ := δ) (hε n)
  exact (compound_maximal_bernstein (band_poisson hN (ε n) δ)
    ((measurable_restrict_measure (MeasurableSet.univ.prod (measurableSet_jumpBand (ε n) δ))).comp hm)
    (measurable_bandMark (ε n) δ) hδ.le (bandMark_bound hδ.le)
    (varianceRate_pos hc r skew hδ) (jumpBand_variance hc.le r skew (hε n) hδ) hT hu).2

@[simp] lemma compensatedSum_zero (c r : ℝ) (skew : Bool)
    (ν : Measure JumpSpace) (δ : ℝ) : compensatedSum c r skew ν δ 0 = 0 := by
  simp [compensatedSum, cutoffSum]

theorem signed_small_maximal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N)
    {δ : ℝ} (hδ : 0 < δ) (T : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    NullMeasurableSet {ω | ∃ t ≤ T, u < |signedLimit c r skew (N ω) t -
      compensatedSum c r skew (N ω) δ t|} P ∧
    P {ω | ∃ t ≤ T, u < |signedLimit c r skew (N ω) t -
      compensatedSum c r skew (N ω) δ t|} ≤
      ENNReal.ofReal (2 * Real.exp
        (-u ^ 2 / (2 * (T * varianceRate c r skew δ + δ * u / 3)))) := by
  rcases eq_or_lt_of_le (show 0 ≤ T from bot_le) with hT | hT
  · subst T
    have he : {ω | ∃ t ≤ (0 : ℝ≥0), u < |signedLimit c r skew (N ω) t -
        compensatedSum c r skew (N ω) δ t|} =ᵐ[P] ∅ := by
      filter_upwards [signed_zero hN hm hc.le] with ω hz
      simp only [mem_setOf_eq, le_zero_iff, exists_eq_left, compensatedSum_zero,
        hz, sub_zero, abs_zero, not_lt.mpr hu.le, mem_empty_iff_false]
    refine ⟨(MeasurableSet.empty.nullMeasurableSet).congr he.symm, ?_⟩
    rw [measure_congr he, measure_empty]
    exact bot_le
  · exact signed_small_maximal_pos hc r skew hN hm hδ hT hu

theorem path_small_maximal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {Y : Ω → Path} {c : ℝ}
    (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N)
    (he : ∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (N ω)) :
    ExponentialMaximal P c r skew Y N := by
  intro δ hδ T u hu
  have he' : {ω | ∃ t ≤ T, u < |smallPart c r skew (Y ω) (N ω) δ t|} =ᵐ[P]
      {ω | ∃ t ≤ T, u < |signedLimit c r skew (N ω) t -
        compensatedSum c r skew (N ω) δ t|} := by
    filter_upwards [he] with ω he
    simp only [mem_setOf_eq, smallPart, he]
  have h := signed_small_maximal hc r skew hN hm hδ T hu
  exact ⟨h.1.congr he'.symm, (measure_congr he').le.trans h.2⟩

end CriticalFK.P31
