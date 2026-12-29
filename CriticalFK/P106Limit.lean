import CriticalFK.P106Null
import CriticalFK.P105Excursion

/-! P106: a limit along a random set of times before a random time is measurable up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P106
open CriticalFK.S05

variable {X : Type*} [MeasurableSpace X]

theorem ev_iff {I : Set ℝ≥0} {σ : ℝ≥0} (hI : ∀ s ∈ I, s < σ) (hσ : 0 < σ) {P : ℝ≥0 → Prop} :
    (∀ᶠ u in 𝓝[I] σ, P u) ↔ ∃ n, rationalTime n < σ ∧ ∀ u, u ∈ I → rationalTime n < u → P u := by
  constructor
  · intro h
    obtain ⟨V, hV, hV'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
    obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds hV ⟨0, hσ⟩
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hl)
    exact ⟨n, hn.2, fun u hu h1 => hV' ⟨hl' ⟨hn.1.trans h1, (hI u hu).le⟩, hu⟩⟩
  · rintro ⟨n, h1, h2⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with u hu hu'
    exact h2 u hu hu'

theorem limit_meas (μ : Measure X) [SFinite μ] {I : X → ℝ≥0 → Prop}
    (mI : MeasurableSet {p : X × ℝ≥0 | I p.1 p.2}) {σ : X → ℝ≥0} (mσ : Measurable σ) {f : X → ℝ≥0 → ℝ}
    (mf : Measurable fun p : X × ℝ≥0 => f p.1 p.2) {L : X → ℝ} (hI : ∀ x s, I x s → s < σ x)
    (hn : ∀ x, (𝓝[{s | I x s}] (σ x)).NeBot) (hL : ∀ x, Tendsto (f x) (𝓝[{s | I x s}] (σ x)) (𝓝 (L x))) :
    AEMeasurable L μ := by
  have h : NullMeasurable L μ := by
    refine @measurable_of_Iio ℝ (NullMeasurableSpace X μ) _ _ _ _ _ _ _ _ fun c => ?_
    show NullMeasurableSet (L ⁻¹' Iio c) μ
    have e : L ⁻¹' Iio c = ⋃ q : ℚ, ⋃ n : ℕ, ({x | (q : ℝ) < c ∧ rationalTime n < σ x} ∩
        {x | ∀ u, I x u → rationalTime n < u → f x u ≤ q}) := by
      ext x
      have hσ : 0 < σ x := by
        have := hn x
        obtain ⟨s, hs⟩ := closure_nonempty_iff.1 ⟨_, mem_closure_iff_nhdsWithin_neBot.2 (hn x)⟩
        exact zero_le.trans_lt (hI x s hs)
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn hx
        obtain ⟨n, h3, h4⟩ := (ev_iff (I := {s | I x s}) (fun s hs => hI x s hs) hσ).1
          ((hL x).eventually (gt_mem_nhds h1))
        exact ⟨q, n, ⟨h2, h3⟩, fun u hu hu' => (h4 u hu hu').le⟩
      · rintro ⟨q, n, ⟨h1, h2⟩, h3⟩
        have := hn x
        exact (le_of_tendsto (hL x) ((ev_iff (I := {s | I x s}) (fun s hs => hI x s hs) hσ).2
          ⟨n, h2, h3⟩)).trans_lt h1
    rw [e]
    refine NullMeasurableSet.iUnion fun q => NullMeasurableSet.iUnion fun n => ?_
    refine ((MeasurableSet.const _).inter (measurableSet_lt measurable_const mσ)).nullMeasurableSet.inter ?_
    refine null_forall μ (E := fun x u => I x u → rationalTime n < u → f x u ≤ q) ?_
    have h1 : MeasurableSet {p : X × ℝ≥0 | rationalTime n < p.2} := measurableSet_lt measurable_const measurable_snd
    exact mI.imp (h1.imp (measurableSet_le mf measurable_const))
  exact h.aemeasurable

end CriticalFK.P106
