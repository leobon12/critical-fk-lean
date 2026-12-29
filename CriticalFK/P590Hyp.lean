import CriticalFK.P1644Marks
import CriticalFK.P1665
import CriticalFK.P1666
import CriticalFK.P548Plan
import CriticalFK.P1514

/-! P590: what the tightness proofs of the charts use of an extraction, proved at once for random size and for
exactly n edges. Everything is a property of almost every sample with its marks. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P590
open S08 I01 P1153 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- The common part of both kinds of extractions. -/
structure Hyp (p : PrimaryData Ω) : Prop where
  prob : IsProbabilityMeasure p.law
  lim : Tendsto p.scale atTop atTop
  pos : ∀ j, 0 < p.scale j
  meas : ∀ j, Measurable (p.finite j)
  tree : Measurable fun ω => (p.limit ω).tree
  labels : PrimaryLabels p
  nice : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P966.Fine p z.1 z.2 ∧ P1665.Nice p z.1 z.2

theorem step_measurable (hf : ∀ j, Measurable (p.finite j)) {j : ℕ} (hP : 1 < p.scale j) (a : S12.Address) (s : Fin 2)
    (i : ℕ) : Measurable fun ω : Ω => (sd (fs (p.finite j ω) a i) s : ℝ) / p.scale j := by
  have hT := P163.clock_pos hP
  have h2 : ⌊F05.peelingTime (p.scale j) * ((i / F05.peelingTime (p.scale j)).toNNReal : ℝ≥0)⌋₊ = i := by
    rw [Real.coe_toNNReal _ (by positivity), mul_div_cancel₀ _ hT.ne', Nat.floor_natCast]
  have h3 : Measurable fun ω => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a :=
    (P505.finitePrimary_measurable (p.scale j) (pairAreaUnit (p.scale j)) a).comp (hf j)
  have h4 := funext fun ω => side_eval hP (p.finite j ω) a s i _ h2
  rw [h4]
  exact (entry_measurable s _).comp h3

theorem mark_measurable (hf : ∀ j, Measurable (p.finite j)) {j : ℕ} (hP : 1 < p.scale j) (a : S12.Address) (s : Fin 2)
    (lo hi : ℚ) (k : ℕ) : Measurable (fun z => markValue p a s lo hi k j z) := by
  have h1 := step_measurable hf hP a s
  have h2 := floor_measurable (F05.peelingTime (p.scale j)) lo hi k
  have h3 := count_measurable h1 h2
  exact h3

/-- **Neutral times.** -/
theorem mark_limits (hl : Tendsto p.scale atTop atTop) (hf : ∀ j, Measurable (p.finite j)) [SFinite p.law]
    (hn : ∀ᵐ ω ∂p.law, ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, MarkLimits p z := by
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  -- one node, one side, one time
  suffices H : ∀ (a : S12.Address) (s : Fin 2) (lo hi : ℚ) (k : ℕ), 0 ≤ lo → lo < hi →
      ∀ᵐ z ∂p.law.prod mosaicMarkLaw, (∃ v, (p.limit z.1).tree a = .inr v) →
        ∃ w, Tendsto (fun j => markValue p a s lo hi k j z) atTop (𝓝 w) by
    have H' := ae_all_iff.mpr fun a => ae_all_iff.mpr fun s => ae_all_iff.mpr fun lo =>
      ae_all_iff.mpr fun hi => ae_all_iff.mpr fun k => ae_all_iff.mpr fun h1 => ae_all_iff.mpr (H a s lo hi k h1)
    filter_upwards [H'] with z hz a hv s lo hi k h1 h2
    exact hz a s lo hi k h1 h2 hv
  intro a s lo hi k h1 h2
  suffices H : ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
      ∃ w, Tendsto (fun j => if 1 < p.scale j then markValue p a s lo hi k j z else 0) atTop (𝓝 w) by
    filter_upwards [H] with z ⟨w, hw⟩ _
    refine ⟨w, hw.congr' ?_⟩
    filter_upwards [hl.eventually_gt_atTop 1] with j hj
    simp [hj]
  refine P662.ae_prod_of_ae_ae (MeasurableSet.nullMeasurableSet ?_) ?_
  · refine measurableSet_exists_tendsto fun j => ?_
    by_cases hj : 1 < p.scale j
    · simpa [hj] using mark_measurable hf hj a s lo hi k
    · simp [hj]
  filter_upwards [hn] with ω hω
  have h1' : (0:ℝ) ≤ lo := by exact_mod_cast h1
  have h2' : (lo:ℝ) < hi := by exact_mod_cast h2
  -- the time avoids a countable set
  have avoid : ∀ S : Set ℝ, S.Countable → ∀ᵐ m ∂mosaicMarkLaw, 0 < m.1 (4, [], k) ∧
      mosaicTime m (.mark lo hi k) ∉ S := by
    intro S hS
    have e1 : ∀ᵐ u ∂seedLaw, lo + ((hi:ℝ) - lo) * u ∉ S := by
      refine ae_restrict_of_ae ?_
      have : ((fun u : ℝ => lo + ((hi:ℝ) - lo) * u) ⁻¹' S).Countable :=
        hS.preimage fun x y h => by
          have h3 : (hi:ℝ) - lo ≠ 0 := by linarith
          simpa [h3] using h
      exact this.ae_notMem volume
    have e2 : ∀ᵐ u ∂seedsLaw, lo + ((hi:ℝ) - lo) * u (4, [], k) ∉ S := by
      have : IsProbabilityMeasure seedLaw := P657.seed_probability
      exact (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) (4, [], k)).quasiMeasurePreserving.ae e1
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae e2,
      Measure.quasiMeasurePreserving_fst.ae P872.interior_ae] with m h3 h4
    exact ⟨(h4 k).1, h3⟩
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · filter_upwards with m
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(P872.present_ae (hω a)).1 ht] with j hj
    simp [markValue, fs, hj, sd]
  · filter_upwards [avoid ((fun t : ℝ≥0 => (t:ℝ)) '' {t | ¬ ContinuousAt (fun t => path v t) t})
      ((jumps_countable (path v)).image _)] with m ⟨h3, h4⟩
    have h5 : 0 ≤ mosaicTime m (.mark lo hi k) := by
      simp only [mosaicTime]; nlinarith
    set t : ℝ≥0 := ⟨_, h5⟩ with htd
    have hct : ContinuousAt (fun t => path v t) t := by
      by_contra h
      exact h4 ⟨t, h, rfl⟩
    obtain ⟨q1, q2⟩ := P873.node_limit ht (hω a)
    have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u s) := by fun_prop
    refine ⟨path v t s, ((h0.tendsto _).comp (P661.tendsto_eval ((hc1.tendsto _).comp q1) hct)).congr' ?_⟩
    filter_upwards [q2, hl.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    have h6 := side_eval hP (p.finite j ω) a s _ t rfl
    simp only [ite_eq_left hP, Function.comp, finitePrimary, hc, Sum.elim_inr, id] at h6 ⊢
    exact h6.symm

/-- **Both kinds of extractions.** -/
theorem hyp_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P965.Extraction p)
    (hm : HasMosaicLimits p) : Hyp p := by
  obtain ⟨X, hlab, hmesh⟩ : P964.Ext p ∧ PrimaryLabels p ∧ ExplorationMesh p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact ⟨P964.ext_raw h1 h3 ⟨hp, hm⟩, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨P964.ext_exact h1 h3 hp, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1⟩
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  refine ⟨pp, X.scale, X.pos, X.finite, X.tree, hlab, ?_⟩
  have hn : ∀ᵐ ω ∂p.law, ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a)) := hlab.mono fun ω h a => (h a).2.2.2
  filter_upwards [P1644.set3_ae h1 h3 hp hm, Measure.quasiMeasurePreserving_fst.ae (hlab.and hmesh),
    mark_limits X.scale X.finite hn, Measure.quasiMeasurePreserving_snd.ae P1341.marks_apart] with z k1 ⟨k2, k3⟩ k4 k5
  have g := k1.ready.base
  have hG := k1.ready.conv.good
  have hgood : P1311.Good p z.1 := ⟨g.scale, g.node, fun a => (k2 a).1, fun a => (k2 a).2.1, g.ring, k3.2.2.2.2, g.life,
    g.len, g.blue, g.req, g.free⟩
  have hquiet : ∀ a v, (p.limit z.1).tree a = .inr v → ∀ (lo hi : ℚ) k (σ : ℝ≥0), lo < hi →
      (σ : ℝ) = mosaicTime z.2 (.mark lo hi k) → G (path v) σ = 0 := fun a v hv lo hi k σ hlt hσ => by
    have := (k1.ready.quiet lo hi k hlt a v hv).1
    rwa [← hσ, Real.toNNReal_coe] at this
  refine ⟨⟨hgood, fun j q => ⟨(k1.ready.seeds j q).1.le, (k1.ready.seeds j q).2⟩, k4, hquiet⟩,
    ⟨hgood, fun a v hv u w hu hw => (P1160.node_good hG hv).jumps hu hw, ⟨hquiet, k5⟩, fun a v hv => ⟨?_, fun lo hi k hlt =>
      (k1.ready.quiet lo hi k hlt a v hv).2⟩, fun j => (P659.weight_support (k1.ready.conv.weight j)).1⟩⟩
  by_contra h
  have h2 := (P1160.node_good hG hv).last _ h
  rw [ENNReal.coe_toNNReal_eq_toReal] at h2
  exact lt_irrefl _ h2

end CriticalFK.P590
