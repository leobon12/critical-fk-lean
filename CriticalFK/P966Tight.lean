import CriticalFK.P551Extraction
import CriticalFK.P574Tight

/-! P966: tightness of images, stated with the outer measure of the bad set. No measurability of the
readings is needed for products, continuous images and unions; the fallback of `Measure.map` is one fixed atom. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P966

variable {X Y E F : Type} [MeasurableSpace X] [MeasurableSpace Y]

/-- Uniform compact containment of the readings `h j` under the measures `μ j`. -/
def OT [TopologicalSpace E] (μ : ℕ → Measure X) (h : ℕ → X → E) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ j, μ j {x | h j x ∉ K} ≤ ε

section top
variable [TopologicalSpace E] [TopologicalSpace F] {μ : ℕ → Measure X}

theorem OT.of_compact {h : ℕ → X → E} (K : Set E) (hK : IsCompact K) (hm : ∀ j x, h j x ∈ K) : OT μ h :=
  fun ε _ => ⟨K, hK, fun j => by
    rw [show {x | h j x ∉ K} = ∅ from eq_empty_iff_forall_notMem.2 fun x hx => hx (hm j x), measure_empty]
    exact zero_le⟩

theorem OT.const (y : E) : OT μ (fun _ _ => y) := .of_compact {y} isCompact_singleton fun _ _ => rfl

theorem OT.of_ae {h h' : ℕ → X → E} (H : OT μ h) (he : ∀ j, ∀ᵐ x ∂μ j, h' j x = h j x) : OT μ h' := by
  intro ε hε
  obtain ⟨K, hK, hj⟩ := H ε hε
  refine ⟨K, hK, fun j => (measure_mono_ae ?_).trans (hj j)⟩
  filter_upwards [he j] with x hx hx'
  rw [← hx]; exact hx'

theorem OT.comp {h : ℕ → X → E} (H : OT μ h) {g : E → F} (hg : Continuous g) : OT μ (fun j x => g (h j x)) := by
  intro ε hε
  obtain ⟨K, hK, hj⟩ := H ε hε
  exact ⟨g '' K, hK.image hg, fun j => (measure_mono (t := {x | h j x ∉ K})
    fun x (hx : g (h j x) ∉ g '' K) hx' => hx (mem_image_of_mem g hx')).trans (hj j)⟩

theorem OT.prod {h : ℕ → X → E} {k : ℕ → X → F} (H : OT μ h) (H' : OT μ k) : OT μ (fun j x => (h j x, k j x)) := by
  intro ε hε
  obtain ⟨K, hK, hj⟩ := H (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨L, hL, hl⟩ := H' (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K ×ˢ L, hK.prod hL, fun j => ?_⟩
  refine (measure_mono (t := {x | h j x ∉ K} ∪ {x | k j x ∉ L}) fun x hx => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (hj j) (hl j)).trans (ENNReal.add_halves ε).le))
  by_contra hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
  exact hx ⟨hn.1, hn.2⟩

theorem OT.pi {ι : Type} [Countable ι] {Z : ι → Type} [∀ i, TopologicalSpace (Z i)] {h : ℕ → X → ∀ i, Z i}
    (H : ∀ i, OT μ (fun j x => h j x i)) : OT μ h := by
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ι
  choose K hK hj using fun i => H i (δ i) (by exact_mod_cast hδ i)
  refine ⟨univ.pi K, isCompact_univ_pi hK, fun j => ?_⟩
  refine (measure_mono (t := ⋃ i, {x | h j x i ∉ K i}) fun x hx => ?_).trans
    ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun i => hj i j).trans hs.le))
  by_contra hn
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hn
  exact hx fun i _ => hn i

/-- The laws themselves, also through the fallback of `Measure.map`. -/
theorem OT.tight_map [MeasurableSpace E] [T2Space E] [OpensMeasurableSpace E] {f : ℕ → X → Y} {g : Y → E}
    (hg : Measurable g) (H : OT μ (fun j x => g (f j x))) :
    IsTightMeasureSet (range fun j => ((μ j).map (f j)).map g) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hj⟩ := H ε hε
  by_cases hY : Nonempty Y
  · refine ⟨insert (g Classical.ofNonempty) K, hK.insert _, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hm := (hK.insert (g (Classical.ofNonempty : Y))).measurableSet.compl
    by_cases hf : AEMeasurable (f j) (μ j)
    · change ((μ j).map (f j)).map g _ ≤ ε
      rw [Measure.map_apply hg hm, Measure.map_apply_of_aemeasurable hf (hg hm)]
      exact (measure_mono (t := {x | g (f j x) ∉ K})
        fun x (hx : g (f j x) ∉ insert _ K) hx' => hx (mem_insert_of_mem _ hx')).trans (hj j)
    · have h0 : μ j ≠ 0 := by
        rintro h0; rw [h0] at hf; exact hf aemeasurable_zero_measure
      change ((μ j).map (f j)).map g _ ≤ ε
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hf h0, Measure.map_apply hg hm,
        Measure.dirac_apply' _ (hg hm), indicator_of_notMem]
      · exact zero_le
      · exact fun h => h (mem_insert _ _)
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨j, rfl⟩
    have : IsEmpty Y := not_nonempty_iff.1 hY
    change ((μ j).map (f j)).map g _ ≤ ε
    rw [Measure.eq_zero_of_isEmpty ((μ j).map (f j)), Measure.map_zero]
    exact zero_le

theorem OT.of_tight [MeasurableSpace E] [T2Space E] [OpensMeasurableSpace E] {h : ℕ → X → E}
    (hm : ∀ j, AEMeasurable (h j) (μ j)) (H : IsTightMeasureSet (range fun j => (μ j).map (h j))) : OT μ h := by
  intro ε hε
  obtain ⟨K, hK, hj⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 H ε hε
  refine ⟨K, hK, fun j => ?_⟩
  have := hj _ ⟨j, rfl⟩
  change (μ j).map (h j) _ ≤ ε at this
  rwa [Measure.map_apply_of_aemeasurable (hm j) hK.measurableSet.compl] at this

/-- It is enough to look near one compact set, for late indices. -/
theorem OT.near [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [StandardBorelSpace E] [∀ j, IsFiniteMeasure (μ j)] {h : ℕ → X → E} (hm : ∀ j, AEMeasurable (h j) (μ j))
    (H : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ U : Set E, IsOpen U → K ⊆ U →
      ∀ᶠ j in atTop, μ j {x | h j x ∉ U} ≤ ε) : OT μ h := by
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  refine .of_tight hm (P574.tight_of_approx _ (fun j => P574.tight_singleton _) fun ε hε => ?_)
  obtain ⟨K, hK, hU⟩ := H ε hε
  refine ⟨K, hK, fun δ hδ => ?_⟩
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hU _ Metric.isOpen_thickening (Metric.self_subset_thickening hδ K)] with j hj
  rwa [Measure.map_apply_of_aemeasurable (hm j) Metric.isOpen_thickening.measurableSet.compl]

end top

/-- Real readings: eventual tails suffice. -/
theorem OT.real {μ : ℕ → Measure X} [∀ j, IsFiniteMeasure (μ j)] {h : ℕ → X → ℝ}
    (hm : ∀ j, AEMeasurable (h j) (μ j))
    (H : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ j in atTop, μ j {x | R < |h j x|} ≤ ε) : OT μ h := by
  refine .near hm fun ε hε => ?_
  obtain ⟨R, hR⟩ := H ε hε
  refine ⟨Icc (-R) R, isCompact_Icc, fun U _ hU => hR.mono fun j hj => (measure_mono fun x hx => ?_).trans hj⟩
  by_contra hn
  exact hx (hU (abs_le.1 (not_lt.1 hn)))

/-! ### Almost sure statements on events -/

section ae
variable {ν : Measure X} [IsFiniteMeasure ν] {S : ℕ → Set X}

/-- Sets which stop at almost every point have small measure. -/
theorem small_of_stops {A : ℕ → Set X} (hA : ∀ j, NullMeasurableSet (A j) ν)
    (h : ∀ᵐ x ∂ν, ∀ᶠ j in atTop, x ∉ A j) {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ j in atTop, ν (A j) ≤ ε := by
  choose T hT hTm hTe using fun j => (hA j).exists_measurable_superset_ae_eq
  have h1 : Tendsto (fun j => ν (A j)) atTop (𝓝 (ν ∅)) := by
    simp only [← measure_congr (hTe _)]
    refine tendsto_measure_of_ae_tendsto_indicator atTop MeasurableSet.empty hTm
      MeasurableSet.univ (measure_ne_top _ _) (.of_forall fun _ => subset_univ _) ?_
    filter_upwards [h, ae_all_iff.2 hTe] with x hx he
    refine hx.mono fun j hj => ?_
    have h2 : (x ∈ T j) = (x ∈ A j) := he j
    rw [h2]
    exact iff_of_false hj (notMem_empty x)
  rw [measure_empty] at h1
  exact (h1.eventually (ge_mem_nhds hε)).mono fun _ h => h

/-- Real readings which are bounded along the events at almost every point. -/
theorem OT.of_bounded (hS : ∀ j, NullMeasurableSet (S j) ν) {h : ℕ → X → ℝ} (hm : ∀ j, AEMeasurable (h j) ν)
    (H : ∀ᵐ x ∂ν, ∃ B : ℝ, ∀ᶠ j in atTop, x ∈ S j → |h j x| ≤ B) : OT (fun j => ν.restrict (S j)) h := by
  refine .real (fun j => (hm j).restrict) fun ε hε => ?_
  let A : ℕ → Set X := fun n => ⋃ j ≥ n, S j ∩ {x | (n : ℝ) < |h j x|}
  have hb : ∀ n j, NullMeasurableSet (S j ∩ {x | (n : ℝ) < |h j x|}) ν := fun n j =>
    (hS j).inter (nullMeasurableSet_lt aemeasurable_const (hm j).norm)
  have hA : ∀ n, NullMeasurableSet (A n) ν := fun n =>
    .iUnion fun j => .iUnion fun _ => hb n j
  obtain ⟨n, hn⟩ := (small_of_stops hA (by
    filter_upwards [H] with x ⟨B, hB⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hB
    obtain ⟨M, hM⟩ := exists_nat_ge B
    filter_upwards [eventually_ge_atTop (max N M)] with n hn hx
    simp only [A, mem_iUnion] at hx
    obtain ⟨j, hj, h1, h2⟩ := hx
    have h3 := hN j ((le_max_left _ _).trans (hn.trans hj)) h1
    have h4 : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    exact absurd h2 (not_lt.2 (h3.trans (hM.trans h4)))) hε).exists
  refine ⟨n, (eventually_ge_atTop n).mono fun j hj => ?_⟩
  rw [Measure.restrict_apply₀' (hS j)]
  refine (measure_mono fun x hx => ?_).trans hn
  exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, hx.2, hx.1⟩⟩

variable [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] [StandardBorelSpace E]

/-- The last value which was read on the events. -/
def lastValue (S : ℕ → Set X) (h : ℕ → X → E) (y : E) : ℕ → X → E
  | 0, x => if x ∈ S 0 then h 0 x else y
  | j + 1, x => if x ∈ S (j + 1) then h (j + 1) x else lastValue S h y j x

omit [IsFiniteMeasure ν] [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
  [SecondCountableTopology E] [BorelSpace E] [StandardBorelSpace E] in
theorem lastValue_measurable (hS : ∀ j, NullMeasurableSet (S j) ν) {h : ℕ → X → E}
    (hm : ∀ j, AEMeasurable (h j) ν) (y : E) (j : ℕ) : AEMeasurable (lastValue S h y j) ν := by
  have key : ∀ j {f g : X → E}, AEMeasurable f ν → AEMeasurable g ν →
      AEMeasurable (fun x => if x ∈ S j then f x else g x) ν := by
    intro j f g hf hg
    obtain ⟨T, -, hT, he⟩ := (hS j).exists_measurable_superset_ae_eq
    refine ⟨fun x => if x ∈ T then hf.mk f x else hg.mk g x, Measurable.ite hT hf.measurable_mk hg.measurable_mk, ?_⟩
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk, he] with x h1 h2 h3
    have h4 : (x ∈ T) = (x ∈ S j) := h3
    simp only [h4, h1, h2]
  induction j with
  | zero => exact key 0 (hm 0) aemeasurable_const
  | succ j ih => exact key (j + 1) (hm _) ih

omit [MeasurableSpace X] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] [StandardBorelSpace E] in
theorem lastValue_tendsto {h : ℕ → X → E} (y : E) {x : X}
    (H : ∃ z, ∀ U ∈ 𝓝 z, ∀ᶠ j in atTop, x ∈ S j → h j x ∈ U) :
    ∃ z, Tendsto (fun j => lastValue S h y j x) atTop (𝓝 z) := by
  by_cases hf : ∃ᶠ j in atTop, x ∈ S j
  · obtain ⟨z, hz⟩ := H
    refine ⟨z, fun U hU => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz U hU)
    obtain ⟨M, hM, hx⟩ := frequently_atTop.1 hf N
    refine mem_map.2 (mem_atTop_sets.2 ⟨M, fun j hj => ?_⟩)
    change lastValue S h y j x ∈ U
    induction j, hj using Nat.le_induction with
    | base =>
      cases M with
      | zero => simpa [lastValue, hx] using hN 0 hM hx
      | succ M => simpa [lastValue, hx] using hN _ hM hx
    | succ j hj ih =>
      by_cases hs : x ∈ S (j + 1)
      · simpa [lastValue, hs] using hN _ (hM.trans (hj.trans (Nat.le_succ j))) hs
      · simpa [lastValue, hs] using ih
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hf)
    refine ⟨lastValue S h y N x, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop N] with j hj
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [ih]; simp [lastValue, hN (j + 1) (hj.trans (Nat.le_succ j))]

/-- **Readings which converge along the events at almost every point are tight on the events.** -/
theorem OT.of_tendsto (hS : ∀ j, NullMeasurableSet (S j) ν) {h : ℕ → X → E} (hm : ∀ j, AEMeasurable (h j) ν)
    (H : ∀ᵐ x ∂ν, ∃ z, ∀ U ∈ 𝓝 z, ∀ᶠ j in atTop, x ∈ S j → h j x ∈ U) :
    OT (fun j => ν.restrict (S j)) h := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact fun ε _ => ⟨∅, isCompact_empty, fun j => by simp [Measure.eq_zero_of_isEmpty]⟩
  let y : E := h 0 Classical.ofNonempty
  let k := lastValue S h y
  have hk : ∀ j, AEMeasurable (k j) ν := lastValue_measurable hS hm y
  have hc : ∀ᵐ x ∂ν, ∃ z, Tendsto (fun j => k j x) atTop (𝓝 z) := H.mono fun x hx => lastValue_tendsto y hx
  obtain ⟨g, hg, hl⟩ := measurable_limit_of_tendsto_metrizable_ae hk hc
  have hO : OT (fun _ => ν) k := by
    refine .near hk fun ε hε => ?_
    obtain ⟨K, hK, h1⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (P574.tight_singleton (ν.map g)) (ε / 2) (ENNReal.half_pos hε.ne')
    have h1 := h1 _ rfl
    rw [Measure.map_apply hg hK.measurableSet.compl] at h1
    refine ⟨K, hK, fun U hU hKU => ?_⟩
    have h2 := small_of_stops (ν := ν) (A := fun j => g ⁻¹' K ∩ {x | k j x ∉ U}) (fun j =>
      (hg hK.measurableSet).nullMeasurableSet.inter ((hk j).nullMeasurableSet_preimage hU.measurableSet.compl)) (by
        filter_upwards [hl] with x hx
        by_cases hgx : g x ∈ K
        · exact (hx.eventually (hU.mem_nhds (hKU hgx))).mono fun j hj h => h.2 hj
        · exact .of_forall fun j h => hgx h.1) (ENNReal.half_pos hε.ne')
    filter_upwards [h2] with j hj
    refine (measure_mono (t := (g ⁻¹' K ∩ {x | k j x ∉ U}) ∪ g ⁻¹' Kᶜ) fun x hx => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add hj h1).trans (ENNReal.add_halves ε).le))
    by_cases hgx : g x ∈ K
    · exact .inl ⟨hgx, hx⟩
    · exact .inr hgx
  intro ε hε
  obtain ⟨K, hK, hj⟩ := hO ε hε
  refine ⟨K, hK, fun j => ?_⟩
  rw [Measure.restrict_apply₀' (hS j)]
  refine (measure_mono fun x hx => ?_).trans (hj j)
  have : k j x = h j x := by cases j <;> simp [k, lastValue, hx.2]
  change k j x ∉ K
  rw [this]; exact hx.1

end ae
end CriticalFK.P966
