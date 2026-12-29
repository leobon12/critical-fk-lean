import CriticalFK.P114Dead
import CriticalFK.P114Clock
import CriticalFK.P114Common
import CriticalFK.P114Regular
import CriticalFK.P114Distinct
import CriticalFK.P114Aperture
import CriticalFK.P149ChildSeparation

/-! P114: **a recorded cut is a point of increase of the quantum clock**: at the quantum time of a cut the completed
graph stops exactly at the real time of the cut. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Marks)
open P100 (Conv)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

/-- Every excursion of the gap closes a loop. -/
def Loops (g : Geometry) : Prop := ∀ n a b, g.excursion n = some (a, b) → g.full a = g.full b

theorem ae_loops (h0 : U4_4_exploration) (hγ : Subcritical γ) : ∀ᵐ g ∂branchLaw (kappa γ), Loops g := by
  have h1 : ∀ᵐ b ∂branchSampleLaw (kappa γ), Loops (branchGeometry (kappa γ) b) := by
    filter_upwards [(h0.2.2 γ hγ).2.2.2.1] with b hb n s t hn
    exact ((hb.2.2.2.2 n s t hn).1).2.1
  have h2 : ∀ᵐ q ∂(Measure.dirac ()).prod (branchSampleLaw (kappa γ)),
      (fun (_ : Unit) b => Loops (branchGeometry (kappa γ) b)) q.1 q.2 :=
    Measure.quasiMeasurePreserving_snd.ae h1
  have h3 := lift_sample h0 hγ (μ := Measure.dirac ()) (p := fun (_ : Unit) b => Loops (branchGeometry (kappa γ) b))
    (Q := fun (_ : Unit) g => Loops g) h2 (fun _ b g hb _ hs n s t hn => by
      rw [hs.full]; exact hb n s t (by rw [← hs.exc]; exact hn))
  have hp : IsProbabilityMeasure (branchLaw (kappa γ)) := (h0.2.2 γ hγ).2.1
  rw [Measure.dirac_prod] at h3
  exact ae_of_ae_map (measurable_prodMk_left).aemeasurable h3

theorem clock_zero (γ : ℝ) (d : MarkedD) (g : Geometry) : quantumClock γ d g 0 = 0 := by
  unfold quantumClock recoveredClock
  have : ∀ n : ℕ, positiveCount (rawCut γ d g) 0 0 ((1 / 2 : ℝ) ^ n) / countRate γ ((1 / 2 : ℝ) ^ n) = 0 := fun n => by
    unfold positiveCount
    have e : {n_1 | ∃ d_1, rawCut γ d g n_1 = some d_1 ∧ d_1.positive = true ∧
        InWindow 0 0 ((1 / 2 : ℝ) ^ n) (2 * (1 / 2 : ℝ) ^ n) d_1} = ∅ := by
      ext m; simp [InWindow]
    rw [e]; simp
  simp only [this]
  exact tendsto_const_nhds.limUnder_eq

theorem ClockOK.nonneg (h : ClockOK γ d g) (s : ℝ≥0) : 0 ≤ quantumClock γ d g s := by
  rw [← clock_zero γ d g]; exact h.mono zero_le

theorem ClockOK.coe (h : ClockOK γ d g) (s : ℝ≥0) : ((quantumClock γ d g s).toNNReal : ℝ) = quantumClock γ d g s :=
  Real.coe_toNNReal _ (h.nonneg s)

theorem clock_past {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration γ d g) : ∃ s, (t : ℝ) < quantumClock γ d g s := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.1 ht
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hu
  exact ⟨u, Real.lt_toNNReal_iff_coe_lt.1 hu⟩

theorem ClockOK.after (h : ClockOK γ d g) {t s : ℝ≥0} (ht : (t : ℝ≥0∞) < duration γ d g) (hs : completeAt γ d g t < s) :
    (t : ℝ) < quantumClock γ d g s := by
  obtain ⟨u, hu, h2⟩ := exists_lt_of_csInf_lt (clock_past ht) hs
  exact lt_of_lt_of_le hu (h.mono h2.le)

theorem clock_before {t s : ℝ≥0} (hs : s < completeAt γ d g t) : quantumClock γ d g s ≤ t :=
  not_lt.1 fun k => absurd (show completeAt γ d g t ≤ s from csInf_le (OrderBot.bddBelow _) k) (not_le.2 hs)

/-- The clock at the completed time. -/
theorem ClockOK.at (h : ClockOK γ d g) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration γ d g) :
    quantumClock γ d g (completeAt γ d g t) = t := by
  refine le_antisymm ?_ ?_
  · by_contra k
    have k := not_le.1 k
    have hne : completeAt γ d g t ≠ 0 := fun e => by
      rw [e, clock_zero] at k; exact absurd k (not_lt.2 t.coe_nonneg)
    have hev : ∀ᶠ s in 𝓝 (completeAt γ d g t), (t : ℝ) < quantumClock γ d g s :=
      h.cont.continuousAt.eventually (lt_mem_nhds k)
    have hb : (𝓝[<] (completeAt γ d g t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hne⟩
    obtain ⟨s, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ s in 𝓝[<] (completeAt γ d g t), s ∈ Iio (completeAt γ d g t) from self_mem_nhdsWithin)).exists
    exact absurd h1 (not_lt.2 (clock_before h2))
  · have hb : (𝓝[>] (completeAt γ d g t)).NeBot := inferInstance
    refine ge_of_tendsto (h.cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (completeAt γ d g t)))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (h.after ht hs).le

/-- All that is used of one run. -/
structure Sound (γ : ℝ) (d : MarkedD) (g : Geometry) : Prop where
  marks : Marks d
  nice : Nice g
  calm : Calm g
  loops : Loops g
  clock : ClockOK γ d g
  /-- at one quantum time there is one cut disk -/
  one : ∀ n m c c', (pinchRun γ d g).offspring n = some c → (pinchRun γ d g).offspring m = some c' →
    Survives (pinchRun γ d g) c.time → c'.time = c.time → c' = c

theorem Sound.fair (h : Sound γ d g) : P100.Fair g := ⟨h.nice.gen.tame, h.nice.gen.full0⟩

theorem ae_sound (h1 : U4_4_exploration) (h2 : U4_4_strip) (h3 : U4_4_clock) (h4 : U4_4_stable) (h5 : ExplorationRegularity)
    (h6 : ExplorationReadout) (hγ : Subcritical γ) :
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), Sound γ p.1 p.2 := by
  have hms : MeasurableSet positiveSplits := MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst)
    (measurableSet_lt measurable_const measurable_snd)
  have hp : IsProbabilityMeasure (branchLaw (kappa γ)) := (h1.2.2 γ hγ).2.1
  filter_upwards [clock_ok h1 h2 h3 hγ, no_common h4 hγ, h5 γ hγ, h6 γ hγ, ae_restrict_mem hms] with z a1 a2 a3 a4 hz
  obtain ⟨hX, -, hreg⟩ := a3
  have hJ := J_prob hγ hz
  filter_upwards [a1, ae_of_ae_map hX a2, hreg, a4, Measure.quasiMeasurePreserving_fst.ae (P112.ae_marks hγ hz),
    Measure.quasiMeasurePreserving_snd.ae (ae_nice h1 hγ), Measure.quasiMeasurePreserving_snd.ae (ae_calm h1 h1.1 h5 h4 hγ),
    Measure.quasiMeasurePreserving_snd.ae (ae_loops h1 hγ)] with p b1 b2 b3 b4 b5 b6 b7 b8
  obtain ⟨-, -, -, -, -, -, -, hon, hoff⟩ := b3
  exact ⟨b5, b6, b7, b8, b1, fun n m c c' hc hc' hs ht => cut_unique (fun t i => hon t i) (fun n c hc => (hoff n c hc).1)
    (fun n c hc => ⟨(b4.2 n c hc).1, (b4.2 n c hc).2.2.1⟩) b2 hc hc' hs ht⟩

/-- Two recorded cuts at one surviving quantum time are the same. -/
theorem Sound.raw_unique (h : Sound γ d g) {n m : ℕ} {x y : PinchDisk S05.D} (hx : rawCut γ d g n = some x)
    (hy : rawCut γ d g m = some y) (hs : ((quantumClock γ d g x.time).toNNReal : ℝ≥0∞) < duration γ d g)
    (he : quantumClock γ d g y.time = quantumClock γ d g x.time) : n = m := by
  by_contra hnm
  have e1 : (pinchRun γ d g).offspring n = some (pinchChild γ d g x) := by
    show (rawCut γ d g n).map _ = _; rw [hx]; rfl
  have e2 : (pinchRun γ d g).offspring m = some (pinchChild γ d g y) := by
    show (rawCut γ d g m).map _ = _; rw [hy]; rfl
  have h1 := h.one n m _ _ e1 e2 hs (by show (quantumClock γ d g y.time).toNNReal = (quantumClock γ d g x.time).toNNReal; rw [he])
  have h2 := congrArg PinchDisk.chart h1
  change y.chart = x.chart at h2
  obtain ⟨c1, -, e3⟩ := P100.raw_iff.1 hx
  obtain ⟨c2, -, e4⟩ := P100.raw_iff.1 hy
  have h3 : x.chart = componentChart (bornRegion d g (rationalPoint n)) := by rw [e3]; rfl
  have h4 : y.chart = componentChart (bornRegion d g (rationalPoint m)) := by rw [e4]; rfl
  have i1 := (c1.chart h.marks h.fair).bij.image_eq
  have i2 := (c2.chart h.marks h.fair).bij.image_eq
  rw [← h3] at i1
  rw [← h4, h2, i1] at i2
  have h5 := P149.rawCut_regions_disjoint hx hy hnm
  rw [← i2, disjoint_self] at h5
  exact (h5 ▸ c1.2.2.1 : rationalPoint n ∈ (⊥ : Set ℂ))

/-- **At the quantum time of a cut the completed graph stops at the cut.** -/
theorem Sound.complete_at_cut (h : Sound γ d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut γ d g n = some x)
    (hs : ((quantumClock γ d g x.time).toNNReal : ℝ≥0∞) < duration γ d g) :
    completeAt γ d g (quantumClock γ d g x.time).toNNReal = x.time := by
  set v := (quantumClock γ d g x.time).toNNReal with hv
  have hvv : (v : ℝ) = quantumClock γ d g x.time := h.clock.coe _
  have h1 : x.time ≤ completeAt γ d g v := by
    by_contra k
    have := h.clock.after hs (not_le.1 k)
    rw [hvv] at this; exact lt_irrefl _ this
  by_contra hne
  have hlt : x.time < completeAt γ d g v := lt_of_le_of_ne h1 fun e => hne e.symm
  obtain ⟨t, ht, htz⟩ := h.nice.thin' hlt
  obtain ⟨m, a, b, hm, h2, h3⟩ := h.nice.cover t htz
  have hat : quantumClock γ d g t = v := le_antisymm (clock_before ht.2) (by rw [hvv]; exact h.clock.mono ht.1.le)
  have hexc : ∀ u ∈ Icc a b, quantumClock γ d g u = v := fun u hu => by
    rw [h.clock.exc m a b hm u hu, ← h.clock.exc m a b hm t ⟨h2.le, h3.le⟩, hat]
  obtain ⟨m', y, hy, y1, y2⟩ := loop_cut h.marks h.nice h.calm γ hm (h.loops m a b hm) (r := max a x.time) (le_max_left _ _)
    (max_lt (h2.trans h3) (ht.1.trans h3))
  have hye := hexc y.time ⟨(le_max_left _ _).trans y1.le, y2⟩
  have hxy : x.time < y.time := (le_max_right _ _).trans_lt y1
  have h5 := h.raw_unique hx hy hs (by rw [hye, hvv])
  subst h5
  rw [hx] at hy
  rw [Option.some.inj hy] at hxy
  exact lt_irrefl _ hxy

end CriticalFK.P114
