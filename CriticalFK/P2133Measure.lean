import CriticalFK.P2044
import CriticalFK.P2051Plan

/-! P2133: from almost every sample to all large sizes. A property of the scenes which is a Borel event at every size and holds from some size on at
almost every sample is `Likely`; if it contains a parameter which depends on the sample, one value serves up to a small mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2133
open I01 P1856 P2051

/-- Protection is a Borel event. -/
theorem protects_measurable (C : Case) {Z : Set ℂ} (hZ : IsCompact Z) : MeasurableSet (C.Protects Z) := by
  have hK : IsCompact ((fun w => C.z + C.a * w) '' Z) := hZ.image (by fun_prop)
  have hs := (P886.surface_borel C.kind C.x C.blocks.1).2.1
  have hg (A : C.Ω × MosaicMarks → ℕ → Bool) (hA : Measurable A) :
      Measurable fun z : C.Ω × MosaicMarks => P591.gaugeRead C.g ((C.x.sphere z.1).1, A z) :=
    (P591.gaugeRead_measurable C.g).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk hA)
  change MeasurableSet {s | I01.BlockProtects C.g C.x C.c C.b ((fun w => C.z + C.a * w) '' Z) s}
  simp only [P591.protects_iff C.g C.x C.c C.b _ hK]
  exact P591.protects_measurable (hg _ (P1994.out_measurable C.blocks.1 C.c C.b))
    (fun i => hg _ (P1994.piece_measurable C.blocks.1 C.c i)) _ _

/-- A Borel property which holds from some size on, at almost every sample of V, fails on V with small mass only. -/
theorem likely_on (C : Case) (bound : ℕ) {Q : Scene → Prop} (mQ : ∀ j, MeasurableSet {s | Q (C.scene j s)}) {V : Set (C.Ω × MosaicMarks)}
    (mV : MeasurableSet V) (h : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ V → ∀ᶠ j in atTop, Q (C.scene j s)) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∀ᶠ j in atTop, C.stage bound j {s | s ∈ V ∧ ¬ Q (C.scene j s)} ≤ θ := by
  have hS := P2046.case_stable C bound
  refine hS.vanish (C := fun j => {s | s ∈ V ∧ ¬ Q (C.scene j s)}) (fun j => (mV.inter (mQ j).compl).nullMeasurableSet) ?_ hθ
  filter_upwards [(ae_allCharts C.x.primary C.c _).1 h bound] with s hs
  by_cases hV : s ∈ V
  · filter_upwards [hs hV] with j hj h1 using h1.2 hj
  · exact .of_forall fun j h1 => hV h1.1

/-- The same with a parameter: a value n which works for one sample from some size on can be chosen for all samples but few. -/
theorem likely_rate (C : Case) (bound : ℕ) {Q : ℕ → Scene → Prop} (mQ : ∀ n j, MeasurableSet {s | Q n (C.scene j s)})
    (mono : ∀ n m S, n ≤ m → Q n S → Q m S)
    (h : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, ∃ n, ∀ᶠ j in atTop, Q n (C.scene j s)) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ n, ∀ᶠ j in atTop, C.stage bound j {s | ¬ Q n (C.scene j s)} ≤ θ := by
  have hS := P2046.case_stable C bound
  set μ := C.law.restrict (stableChartEvent C.x.primary C.c bound) with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hS.fin
  let V : ℕ → Set (C.Ω × MosaicMarks) := fun n => {s | ∀ᶠ j in atTop, Q n (C.scene j s)}
  have mV (n) : MeasurableSet (V n) := by
    have : V n = ⋃ i, ⋂ j, ⋂ (_ : i ≤ j), {s | Q n (C.scene j s)} := by
      ext s; simp [V, eventually_atTop]
    rw [this]
    exact .iUnion fun i => .iInter fun j => .iInter fun _ => mQ n j
  have h3 : θ / 3 ≠ 0 := (ENNReal.div_pos hθ (by norm_num)).ne'
  have ht : Tendsto (fun n => μ (V n)ᶜ) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => (V n)ᶜ) (fun n => (mV n).compl.nullMeasurableSet)
      (fun a b hab => compl_subset_compl.2 fun s hs => hs.mono fun j hj => mono a b _ hab hj) ⟨0, measure_ne_top _ _⟩
    have h2 : μ (⋂ n, (V n)ᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [(ae_allCharts C.x.primary C.c _).1 h bound] with s ⟨n, hn⟩ hc
      exact mem_iInter.1 hc n hn
    rwa [h2] at h1
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds (pos_iff_ne_zero.2 h3))).exists
  refine ⟨n, ?_⟩
  filter_upwards [likely_on C bound (mQ n) (mV n) (.of_forall fun s hs => hs) h3, hS.outside.eventually (ge_mem_nhds (pos_iff_ne_zero.2 h3))] with j a1 a2
  calc C.stage bound j {s | ¬ Q n (C.scene j s)}
      ≤ C.stage bound j ({s | s ∈ V n ∧ ¬ Q n (C.scene j s)} ∪ (V n)ᶜ) := by
        refine measure_mono fun s hs => ?_
        by_cases hV : s ∈ V n
        · exact .inl ⟨hV, hs⟩
        · exact .inr hV
    _ ≤ θ / 3 + (θ / 3 + θ / 3) := (measure_union_le _ _).trans (add_le_add a1 ((hS.stage_le j _).trans (add_le_add hn a2)))
    _ = θ := by rw [← add_assoc]; exact ENNReal.add_thirds θ

/-- Protected sets are covered with large probability. -/
theorem covers_likely (C : Case) {Z : Set ℂ} (hZ : IsCompact Z) (bound : ℕ) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    Likely C Z bound θ fun S => S.Covers Z :=
  likely_on C bound (Q := fun S => S.Covers Z) (fun j => P2044.covers_measurable C j hZ) (protects_measurable C hZ)
    (.of_forall fun _ hs => P2044.covers_late C hs) hθ

theorem fit_likely (C : Case) (Z : Set ℂ) (bound : ℕ) (θ : ℝ≥0∞) : Likely C Z bound θ Scene.Fit := by
  refine .of_forall fun j => le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
  have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bound j) :=
    P1115.event_measurable C.x.primary C.c bound j ((P886.surface_borel C.kind C.x C.blocks.1).1 j)
  filter_upwards [P2127.stage_bit C _, ae_restrict_mem hE] with s h1 h2 h3
  exact h3.2 ⟨⟨C.sep, h1 j⟩, h2.2⟩

/-- Two likely properties. -/
theorem Likely.of_two {C : Case} {Z : Set ℂ} {bound : ℕ} {θ : ℝ≥0∞} {Q R T : Scene → Prop} (h : Likely C Z bound (θ / 2) Q)
    (h' : Likely C Z bound (θ / 2) R) (ht : ∀ S, Q S → R S → T S) : Likely C Z bound θ T := by
  filter_upwards [h, h'] with j a1 a2
  refine (measure_mono (t := {s | s ∈ C.Protects Z ∧ ¬ Q (C.scene j s)} ∪ {s | s ∈ C.Protects Z ∧ ¬ R (C.scene j s)}) fun s hs => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add a1 a2).trans (ENNReal.add_halves θ).le))
  by_cases hq : Q (C.scene j s)
  · exact .inr ⟨hs.1, fun hr => hs.2 (ht _ hq hr)⟩
  · exact .inl ⟨hs.1, hq⟩

end CriticalFK.P2133
