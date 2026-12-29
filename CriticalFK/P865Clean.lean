import CriticalFK.P536
import CriticalFK.P659Law
import CriticalFK.I01StatementsChartCompiler
import Mathlib.Topology.MetricSpace.Thickening

/-! P865: users can always supply `I01.CleanAt`. If the protected sets are closed
r-neighbourhoods of fixed compact sets, all but countably many radii r are good at almost every
sample: a bad radius is a value which the distance from a limiting piece to the compact set takes with
positive mass. Only Borel charts and Borel finite maps are used, no law of the maps; so this holds
for random and for exact sizes. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P865
open I01

/-- Distance of two sets. -/
def gap (K H : Set ST1.Sphere) : ℝ≥0∞ := ⨅ x ∈ K, Metric.infEDist x H

theorem gap_le_iff {K : Set ST1.Sphere} (H : Set ST1.Sphere) (hK : IsClosed K) (r : ℝ) :
    gap K H ≤ ENNReal.ofReal r ↔ (K ∩ Metric.cthickening r H).Nonempty := by
  constructor
  · intro h
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp [gap] at h
    obtain ⟨x, hx, hm⟩ := hK.isCompact.exists_isMinOn hne
      (Metric.continuous_infEDist (s := H)).continuousOn
    exact ⟨x, hx, (le_iInf₂ fun y hy => hm hy).trans h⟩
  · rintro ⟨x, hx, hr⟩
    exact (iInf₂_le x hx).trans hr

/-- A piece which touches the closed neighbourhood and misses its interior has distance r. -/
theorem gap_eq_of_touch {K H : Set ST1.Sphere} (hK : IsClosed K) {r : ℝ}
    (h1 : (K ∩ Metric.cthickening r H).Nonempty)
    (h2 : ¬ (K ∩ interior (Metric.cthickening r H)).Nonempty) : gap K H = ENNReal.ofReal r := by
  refine le_antisymm ((gap_le_iff H hK r).2 h1) (le_iInf₂ fun x hx => ?_)
  by_contra hn
  exact h2 ⟨x, hx, interior_maximal (Metric.thickening_subset_cthickening r H)
    Metric.isOpen_thickening (not_le.1 hn)⟩

section
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)

theorem gap_measurable (hf : ∀ j, Measurable (p.finite j)) (hc : HasMeasurableCharts p)
    (h i : ℕ) (H : Set ST1.Sphere) :
    Measurable fun z : Ω × MosaicMarks =>
      gap (spatialUpperLimit fun j => retainedCell p j z.1 h z.2 i) H := by
  refine measurable_of_Iic fun t => ?_
  rcases eq_or_ne t ∞ with rfl | ht
  · simp
  have := P536.Hits.upper (fun j => P536.cell_hits p j h (hf j) (hc j).1) i
    (Metric.cthickening t.toReal H) Metric.isClosed_cthickening.isCompact
  convert this using 1
  ext z
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
  rw [← gap_le_iff H (P536.upper_closed _), ENNReal.ofReal_toReal ht]

/-- **Almost every radius is clean**, with an at most countable set of exceptions. -/
theorem clean_radii [SFinite p.law] (hf : ∀ j, Measurable (p.finite j))
    (hc : HasMeasurableCharts p) {B : ℕ} (H : Fin B → Set ST1.Sphere) :
    {r : ℝ | 0 < r ∧ ¬ ∀ b : S12.PrivateBuffers B ST1.Sphere,
      (∀ a, b.protection a = Metric.cthickening r (H a)) →
        ∀ᵐ ω ∂p.law, CleanAt p b ω}.Countable := by
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  let g : ℕ × ℕ × Fin B → Ω × MosaicMarks → ℝ≥0∞ := fun q z =>
    gap (spatialUpperLimit fun j => retainedCell p j z.1 q.1 z.2 q.2.1) (H q.2.2)
  let bad : ℕ × ℕ × Fin B → Set ℝ≥0∞ := fun q =>
    {t | 0 < (p.law.prod mosaicMarkLaw) {z | g q z = t}}
  have hcount : (⋃ q, bad q).Countable := countable_iUnion fun q =>
    Measure.countable_meas_level_set_pos (gap_measurable p hf hc q.1 q.2.1 (H q.2.2))
  refine ((hcount.image ENNReal.toReal)).mono ?_
  rintro r ⟨hr, hn⟩
  by_contra hr'
  refine hn fun b hb => ?_
  have key : ∀ q : ℕ × ℕ × Fin B, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
      g q (ω, m) ≠ ENNReal.ofReal r := by
    intro q
    have h0 : (p.law.prod mosaicMarkLaw) {z | g q z = ENNReal.ofReal r} = 0 := by
      by_contra h0
      exact hr' ⟨ENNReal.ofReal r, mem_iUnion.2 ⟨q, pos_iff_ne_zero.2 h0⟩,
        ENNReal.toReal_ofReal hr.le⟩
    exact Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h0)
  filter_upwards [ae_all_iff.2 key] with ω hω h
  filter_upwards [ae_all_iff.2 fun q : ℕ × Fin B => hω (h, q.1, q.2)] with m hm _ i _ a hit
  rw [hb a] at hit ⊢
  by_contra hn
  exact hm (i, a) (gap_eq_of_touch (P536.upper_closed _) hit hn)

/-- Good radii exist below every bound. -/
theorem exists_clean_radius [SFinite p.law] (hf : ∀ j, Measurable (p.finite j))
    (hc : HasMeasurableCharts p) {B : ℕ} (H : Fin B → Set ST1.Sphere) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r < δ ∧ ∀ b : S12.PrivateBuffers B ST1.Sphere,
      (∀ a, b.protection a = Metric.cthickening r (H a)) → ∀ᵐ ω ∂p.law, CleanAt p b ω := by
  by_contra hn
  push Not at hn
  refine (Cardinal.Real.Ioo_countable_iff.1 ((clean_radii p hf hc H).mono ?_)).not_gt hδ
  rintro r ⟨h0, h1⟩
  refine ⟨h0, fun h => ?_⟩
  obtain ⟨b, hb, h2⟩ := hn r h0 h1
  exact h2 ((h b hb).mono fun _ h hn => hn h)

/-- **What a user needs.** Every separated family can be enlarged as little as he likes to a clean
one: inner sets and buffers stay, the old protected sets lie inside of the new ones, and a free place
stays free. -/
theorem exists_clean [SFinite p.law] (hf : ∀ j, Measurable (p.finite j))
    (hc : HasMeasurableCharts p) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (hb : b.Separated) {ε : ℝ} (hε : 0 < ε) :
    ∃ b' : S12.PrivateBuffers B ST1.Sphere, b'.Separated ∧ b'.inner = b.inner ∧
      b'.buffer = b.buffer ∧ (∀ a, b.protection a ⊆ interior (b'.protection a)) ∧
      (∀ a, b'.protection a ⊆ Metric.cthickening ε (b.protection a)) ∧
      ((interior (reserveRegion b)).Nonempty → (interior (reserveRegion b')).Nonempty) ∧
      ∀ᵐ ω ∂p.law, CleanAt p b' ω := by
  have hfit : ∀ a, ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ (b.protection a) ⊆ b.buffer a := fun a =>
    (hb.1 a).2.1.exists_cthickening_subset_open (hb.1 a).2.2.1 (hb.1 a).2.2.2.2
  have hroom : ∃ δ : ℝ, 0 < δ ∧ ((interior (reserveRegion b)).Nonempty →
      (interior (⋃ a, Metric.cthickening δ (b.protection a))ᶜ).Nonempty) := by
    by_cases hr : (interior (reserveRegion b)).Nonempty
    swap
    · exact ⟨1, one_pos, fun h => (hr h).elim⟩
    obtain ⟨q, hq⟩ := hr
    have hq' : ∀ a, q ∉ b.protection a := fun a ha =>
      interior_subset hq (mem_iUnion.2 ⟨a, ha⟩)
    have h1 : ∀ a, ∀ᶠ δ : ℝ in 𝓝[>] 0, q ∉ Metric.cthickening δ (b.protection a) := by
      intro a
      obtain ⟨δ, hδ, h⟩ := isCompact_singleton.exists_cthickening_subset_open
        (hb.1 a).2.1.isClosed.isOpen_compl (singleton_subset_iff.2 (hq' a))
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht hqt
      rw [(hb.1 a).2.1.cthickening_eq_biUnion_closedBall ht.1.le] at hqt
      obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 hqt
      refine h (Metric.mem_cthickening_of_dist_le y q δ {q} rfl ?_) hy
      rw [dist_comm]; exact (Metric.mem_closedBall.1 hd).trans ht.2.le
    obtain ⟨δ, h2, hδ⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
    refine ⟨δ, hδ, fun _ => ⟨q, ?_⟩⟩
    rw [(isClosed_iUnion_of_finite fun a => Metric.isClosed_cthickening).isOpen_compl.interior_eq]
    simpa using h2
  choose δ hδ hδ' using hfit
  obtain ⟨ρ, hρ, hroom⟩ := hroom
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℝ, (∀ a, η < δ a) ∧ 0 < η :=
    ((eventually_all.2 fun a => (eventually_lt_nhds (hδ a)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨r, hr0, hr, hclean⟩ := exists_clean_radius p hf hc b.protection
    (lt_min hη0 (lt_min hρ hε))
  have hrη : r < η := hr.trans_le (min_le_left _ _)
  have hrρ : r < ρ := hr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrε : r < ε := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hin : ∀ a, b.protection a ⊆ interior (Metric.cthickening r (b.protection a)) := fun a =>
    (Metric.self_subset_thickening hr0 _).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  let b' : S12.PrivateBuffers B ST1.Sphere :=
    ⟨b.inner, fun a => Metric.cthickening r (b.protection a), b.buffer⟩
  refine ⟨b', ⟨fun a => ⟨(hb.1 a).1, Metric.isClosed_cthickening.isCompact, (hb.1 a).2.2.1, ?_, ?_⟩,
    hb.2⟩, rfl, rfl, hin, fun a => Metric.cthickening_mono hrε.le _, fun h => ?_,
    hclean b' fun _ => rfl⟩
  · exact (hb.1 a).2.2.2.1.trans (interior_subset.trans (hin a))
  · exact (Metric.cthickening_mono (hrη.trans (hη a)).le _).trans (hδ' a)
  · refine (hroom h).mono (interior_mono (compl_subset_compl.2 ?_))
    exact iUnion_mono fun a => Metric.cthickening_mono hrρ.le _

end

#print axioms clean_radii
#print axioms exists_clean
end CriticalFK.P865
