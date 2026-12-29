import CriticalFK.P558Plan
import CriticalFK.P1311Law
import CriticalFK.P1341Transfer
import CriticalFK.P1302Borel
import CriticalFK.P1115
import CriticalFK.P967Disks
import CriticalFK.P564Joint
import CriticalFK.P505

/-! P949: the chunk discrepancies divided by the scale vanish in mean on the finite charts.
On the stable chart they vanish at almost every sample (balanced ring slices, `P1311`); the part of
a finite chart off the stable chart has vanishing mass (`P1341.excess_tendsto`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P949
open I01 P558

theorem bound_nonneg (c : FiniteChartCode) {C P : ℝ} (hC : 0 ≤ C) (hP : 0 < P)
    (x : PalmSample) (m : MosaicMarks) : 0 ≤ discrepancyBound c C x P m :=
  le_min zero_le_one (by positivity)

theorem bound_measurable (c : FiniteChartCode) (C P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => discrepancyBound c C z.1 P z.2 := by
  have h : ∀ i, Measurable fun z : PalmSample × MosaicMarks =>
      |((chartCoordinates c.key z.1 P z.2).e i : ℝ)| := fun i =>
    (measurable_of_countable fun n : ℤ => |(n : ℝ)|).comp ((P1302.coordinates_measurable c P).2 i)
  have hs := Finset.measurable_sum Finset.univ fun i _ => h i
  exact measurable_const.min (((hs.const_add 1).div_const P).const_mul C)

/-- The pointwise limit, from the limits of the single discrepancies. -/
theorem bound_tendsto (c : FiniteChartCode) (C : ℝ) {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    (x : ℕ → PalmSample) (m : MosaicMarks)
    (h : ∀ i, Tendsto (fun j => ((chartCoordinates c.key (x j) (P j) m).e i : ℝ) / P j) atTop (𝓝 0)) :
    Tendsto (fun j => discrepancyBound c C (x j) (P j) m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => (1 + ∑ i, |((chartCoordinates c.key (x j) (P j) m).e i : ℝ)|) / P j)
      atTop (𝓝 0) := by
    have h2 := hP.inv_tendsto_atTop.add (tendsto_finsetSum Finset.univ fun i _ => (h i).abs)
    simp only [abs_zero, Finset.sum_const_zero, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    simp only [Pi.inv_apply, abs_div, abs_of_pos hj]
    rw [add_div, Finset.sum_div, one_div]
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).min (h1.const_mul C)
  simpa [discrepancyBound] using h3

/-- Splitting a finite chart at the stable chart. -/
theorem split_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {E S : Set α} (hS : MeasurableSet S)
    (hSf : μ S ≠ ⊤) (hEf : μ E ≠ ⊤) {f : α → ℝ} (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) (h1 : ∀ z, f z ≤ 1) :
    ∫ z in E, f z ∂μ ≤ ∫ z in S, f z ∂μ + (μ (E \ S)).toReal := by
  have hb : ∀ z, ‖f z‖ ≤ 1 := fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 z)]; exact h1 z
  have hi : ∀ A, μ A ≠ ⊤ → IntegrableOn f A μ := fun A hA =>
    Measure.integrableOn_of_bounded hA hf.aestronglyMeasurable (ae_of_all _ hb)
  rw [← integral_inter_add_sdiff hS (hi E hEf)]
  refine add_le_add ?_ ?_
  · exact setIntegral_mono_set (hi S hSf) (ae_of_all _ h0)
      (ae_of_all _ fun _ hz => hz.2)
  · have h2 : μ (E \ S) < ⊤ := (measure_mono sdiff_subset).trans_lt hEf.lt_top
    have h3 := norm_setIntegral_le_of_norm_le_const h2 fun z _ => hb z
    rw [one_mul] at h3
    exact (Real.le_norm_self _).trans h3

/-- Dominated convergence on `S`, and the rest by its mass. -/
theorem mean_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α} {S : Set α}
    (hS : MeasurableSet S) (hSf : μ S ≠ ⊤) (hEf : ∀ j, μ (E j) ≠ ⊤) {f : ℕ → α → ℝ}
    (hf : ∀ j, Measurable (f j)) (h0 : ∀ j z, 0 ≤ f j z) (h1 : ∀ j z, f j z ≤ 1)
    (hlim : ∀ᵐ z ∂μ.restrict S, Tendsto (fun j => f j z) atTop (𝓝 0))
    (hout : Tendsto (fun j => μ (E j \ S)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ z in E j, f j z ∂μ) atTop (𝓝 0) := by
  have hin : Tendsto (fun j => ∫ z in S, f j z ∂μ) atTop (𝓝 0) := by
    have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hSf.lt_top⟩
    have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict S) (F := f)
      (f := fun _ => 0) (fun _ => (1 : ℝ)) (fun j => (hf j).aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 j z)]; exact h1 j z) hlim
    simpa using h
  have hsum := hin.add ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hout)
  rw [ENNReal.toReal_zero, add_zero] at hsum
  exact squeeze_zero (fun j => integral_nonneg fun z => h0 j z)
    (fun j => split_le hS hSf (hEf j) (hf j) (h0 j) (h1 j)) hsum

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem stable_measurable (hx : ∀ j, Measurable (p.finite j)) (c : FiniteChartCode) (bound : ℕ) :
    MeasurableSet (stableChartEvent p c bound) := by
  have : stableChartEvent p c bound = ⋃ N, ⋂ j ≥ N, finiteChartEvent p c bound j := by
    ext z; simp [stableChartEvent, eventually_atTop]
  rw [this]
  exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p c bound j (hx j)

/-- On the stable chart the common bound vanishes at almost every sample. -/
theorem stable_limit (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem)
    (hmk : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) (C : ℝ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw).restrict (stableChartEvent p c bound),
      Tendsto (fun j => discrepancyBound c C (p.finite j z.1) (p.scale j) z.2) atTop (𝓝 0) := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hslice : ∀ᵐ ω ∂p.law, SliceBalance p ω :=
    (P872.mesh_of_marked hmk).mono fun _ h => h.2.2.2.2
  have hgood : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1311.Good p z.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (P1311.good_ae hmk hslice (P1311.limitCutoffs_of h1 h2 Ω p hmk))
  filter_upwards [ae_restrict_of_ae hgood,
    ae_restrict_mem (stable_measurable (fun j => (hmk.1.2.1 j).2.1) c bound)] with z hg hz
  have hr : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.mono fun j hj => hj.2
  exact bound_tendsto c C hmk.1.1 (fun j => p.finite j z.1) z.2 (P1311.discrepancy_limit hg hr)

theorem excess (F : LocalReaders) (L : BlockLimits Ω) (hp : IsBlockExtraction p F L)
    (c : FiniteChartCode) (bound : ℕ) :
    Tendsto (fun j => (p.law.prod mosaicMarkLaw)
      (finiteChartEvent p c bound j \ stableChartEvent p c bound)) atTop (𝓝 0) :=
  P1341.excess_tendsto hp (fun j => P564.finiteJoint_measurable (hp.1.1.2.1 j).2.1 (hp.1.1.2.1 j).1
    P505.FiniteFanRealization_of P967.readout_borel P967.cut_borel hp.2.1.1) bound

theorem finite_masses (F : LocalReaders) (L : BlockLimits Ω) (hp : IsBlockExtraction p F L)
    (c : FiniteChartCode) (bound : ℕ) :
    (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ ⊤ ∧
      ∀ j, (p.law.prod mosaicMarkLaw) (finiteChartEvent p c bound j) ≠ ⊤ := by
  have h := hp.2.2.2.2.2 c bound
  refine ⟨?_, fun j => ?_⟩
  · have := h.2.1
    have := measure_ne_top (limitChartMeasure p c bound) univ
    rwa [limitChartMeasure, Measure.restrict_apply_univ] at this
  · have := h.2.2.1 j
    have := measure_ne_top (finiteChartMeasure p c bound j) univ
    rwa [finiteChartMeasure, Measure.restrict_apply_univ] at this

theorem comp_test {f : PalmSample × MosaicMarks → ℝ} (hf : Measurable f) {j : ℕ}
    (hx : Measurable (p.finite j)) : Measurable fun z : Ω × MosaicMarks => f (p.finite j z.1, z.2) := by
  have h : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1, z.2) :=
    (hx.comp measurable_fst).prodMk measurable_snd
  exact hf.comp h

theorem test_measurable (hx : ∀ j, Measurable (p.finite j)) (c : FiniteChartCode) (C : ℝ) (j : ℕ) :
    Measurable fun z : Ω × MosaicMarks => discrepancyBound c C (p.finite j z.1) (p.scale j) z.2 := by
  have h := comp_test (bound_measurable c C (p.scale j)) (hx j)
  exact h

theorem test_le (c : FiniteChartCode) (C : ℝ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    discrepancyBound c C x P m ≤ 1 := min_le_left _ _

theorem chart_decay (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem)
    (F : LocalReaders) (L : BlockLimits Ω) (hp : IsBlockExtraction p F L)
    (c : FiniteChartCode) (bound : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun j => ∫ z in finiteChartEvent p c bound j,
      discrepancyBound c C (p.finite j z.1) (p.scale j) z.2 ∂(p.law.prod mosaicMarkLaw)) atTop (𝓝 0) := by
  have hx : ∀ j, Measurable (p.finite j) := fun j => (hp.1.1.2.1 j).2.1
  have hm := finite_masses F L hp c bound
  exact mean_tendsto (E := finiteChartEvent p c bound) (S := stableChartEvent p c bound)
    (f := fun j z => discrepancyBound c C (p.finite j z.1) (p.scale j) z.2)
    (stable_measurable hx c bound) hm.1 hm.2 (test_measurable hx c C)
    (fun j z => bound_nonneg c hC (hp.1.1.2.1 j).1 _ _) (fun j z => test_le c C _ _ _)
    (stable_limit h1 h2 hp.1 c bound C) (excess F L hp c bound)

/-- **Actual discrepancy decay.** -/
theorem Gap8_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P558.Gap8 := by
  intro Ω _ p F L hp c _ bound C hC
  exact chart_decay h1 h2 F L hp c bound hC

end CriticalFK.P949
#print axioms CriticalFK.P949.Gap8_of
