import CriticalFK.P104Post
import CriticalFK.P104Cont
import CriticalFK.P104Limit
import CriticalFK.S05Statements5
import CriticalFK.S05Statements2

/-! P104: the almost sure facts of one exploration, the canonical field along it, and its representation. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open S05
open P103 (Tame)
open S04 (diskState uncayley compactify)
open LQGMetric (pairJ CoordJ)

variable {γ : ℝ} {A : Set HField}

/-! ### The parent -/

theorem Parent.unit {d : MarkedD} (H : Parent γ A d) : unitField γ d.1.1 = chg γ dWin uncayley (ofStrip γ d.1.1.1) := unit_eq H.state

theorem parent_good (h : S04.Subcritical γ) (hAF : ∀ k ∈ A, Fine γ k) {d : MarkedD} (H : Parent γ A d) :
    Sk03.AreaGood γ (unitField γ d.1.1) ∧ IsFiniteMeasure (parentArea γ (unitField γ d.1.1)) ∧
      ∀ O ⊆ points dWin, IsOpen O → O.Nonempty → parentArea γ (unitField γ d.1.1) O ≠ 0 := by
  have hγ := P90.sub_mem h
  have K := hAF _ H.mem
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ K.area P88.conf_uncayley
  rw [H.unit]
  refine ⟨h1, ⟨?_⟩, fun O hO hOo hOn => ?_⟩
  · unfold parentArea
    rw [Measure.smul_apply, smul_eq_mul, S13R1.qArea_inter, univ_inter, h2 _ Subset.rfl dWin.isOpen.measurableSet]
    exact ENNReal.mul_lt_top (cA_ne h).2.lt_top ((measure_mono (subset_univ _)).trans_lt K.fin.lt_top)
  · unfold parentArea
    rw [Measure.smul_apply, smul_eq_mul, h2 O hO hOo.measurableSet]
    exact mul_ne_zero (cA_ne h).1 (K.supp _ (P88.conf_uncayley.maps.mono_left hO).image_subset
      (QuantumZipper.CA.isOpen_image_of_injOn dWin.isOpen P88.conf_uncayley.diff P88.conf_uncayley.inj hOo hO) (hOn.image _))

/-! ### The facts of a sample -/

/-- The almost sure facts of the parent, the branch and the readout which are used. -/
structure Sample (γ : ℝ) (A : Set HField) (p : MarkedD × Geometry) : Prop where
  par : Parent γ A p.1
  tame : Tame p.2
  pos : ∀ t, Survives (pinchRun γ p.1 p.2) t → (pinchRun γ p.1 p.2).lengths.val t ∈ positiveSplits
  rem : ∀ t, Survives (pinchRun γ p.1 p.2) t → ∃ c, (pinchRun γ p.1 p.2).remaining t = some c
  dead : ∀ t, ¬ Survives (pinchRun γ p.1 p.2) t → (pinchRun γ p.1 p.2).lengths.val t = 0
  read : ∀ t c, (pinchRun γ p.1 p.2).remaining t = some c → IsComponentChart (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t)) c.chart ∧
    c.disk.1 = pulledDisk γ p.1.1.1 c.chart ∧ c.chart c.target = p.1.2 ∧ ‖c.disk.2‖ = 1 ∧ ‖c.target‖ = 1 ∧ c.disk.2 ≠ c.target

/-- Almost every sample is good, for almost every split. -/
theorem sample_ae (h1 : CriticalFK.S05.ExplorationRegularity) (h2 : CriticalFK.S05.ExplorationReadout) (h3 : CriticalFK.S05.U4_4_exploration)
    (hγ : S05.Subcritical γ) (hAm : MeasurableSet A) (hA : ∀ s : ℝ, ∀ᵐ ω ∂S04.shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A) :
    ∀ᵐ z ∂volume.restrict positiveSplits, z ∈ positiveSplits ∧ AEMeasurable (fun p : MarkedD × Geometry => pinchRun γ p.1 p.2)
      ((J γ z).prod (branchLaw (kappa γ))) ∧ IsProbabilityMeasure (pinchExplorationLaw γ z) ∧ ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), Sample γ A p := by
  have hB := (h3.2.2 γ hγ).2.1
  filter_upwards [h1 γ hγ, h2 γ hγ, ae_restrict_mem isOpen_positive.measurableSet] with z a1 a2 hz
  refine ⟨hz, a1.1, a1.2.1, ?_⟩
  filter_upwards [a1.2.2, a2, Measure.quasiMeasurePreserving_fst.ae (parent_ae (P101.sub_iff.1 hγ) hAm hA hz),
    Measure.quasiMeasurePreserving_snd.ae (P103.ae_tame h3 hγ)] with p b1 b2 b3 b4
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := b1
  refine ⟨b3, b4, c1, c2, fun t ht => (c3 t ht).2, fun t c hc => ?_⟩
  obtain ⟨d1, d2, -, d4, d5, -, d7, d8, d9, -⟩ := b2.1 t c hc
  exact ⟨d1, d2, d5, by rw [← d4]; exact d7, d8, by rw [← d4]; exact d9⟩

variable {p : MarkedD × Geometry}

theorem Sample.data (H : Sample γ A p) {t : ℝ≥0} {c : Component S05.D} (hc : (pinchRun γ p.1 p.2).remaining t = some c) : CompData γ p t c := by
  obtain ⟨a1, a2, a3, -, a5, -⟩ := H.read t c hc
  obtain ⟨b1, b2⟩ := P103.remaining_spec hc
  exact ⟨b1, b2, a1, a2, a5, a3⟩

/-- The split at a surviving time, read on the remaining disk. -/
theorem Sample.split (H : Sample γ A p) (hγ : γ ≠ 2) {t : ℝ≥0} {c : Component S05.D} (hc : (pinchRun γ p.1 p.2).remaining t = some c) :
    (S04.arcMeasure (c.disk.1.2.2 : Measure ℂ) c.disk.2 c.target univ).toReal = ((pinchRun γ p.1 p.2).lengths.val t).1 ∧
      ((c.disk.1.2.2 : Measure ℂ) univ).toReal = total ((pinchRun γ p.1 p.2).lengths.val t) := by
  have hs : (t : ℝ≥0∞) < duration γ p.1 p.2 := (P103.remaining_spec hc).1
  have hpos := H.pos t hs
  have hc' : stateAt γ p.1 p.2 (completeAt γ p.1 p.2 t) = c := by
    change (if (t : ℝ≥0∞) < duration γ p.1 p.2 then some (stateAt γ p.1 p.2 (completeAt γ p.1 p.2 t)) else none) = some c at hc
    rw [ite_eq_left hs] at hc; exact Option.some.inj hc
  have hl : (pinchRun γ p.1 p.2).lengths.val t = splitAt γ p.1 p.2 (completeAt γ p.1 p.2 t) := by
    change (lengthReadout γ p.1 p.2).val t ∈ positiveSplits at hpos
    show (lengthReadout γ p.1 p.2).val t = _
    rw [lengthReadout_ne_two hγ] at hpos ⊢
    dsimp only at hpos ⊢
    split_ifs at hpos ⊢ with h1
    · exact ite_eq_left hs
    · exact absurd hpos.1 (lt_irrefl (0 : ℝ))
  rw [hl]
  subst hc'
  exact ⟨rfl, (add_sub_cancel _ _).symm⟩

/-- The canonical field of the remaining disk, by its coordinates. -/
def rd (γ : ℝ) (e : E) (t : ℝ≥0) : CoordJ → ℝ :=
  (e.remaining t).elim 0 fun c => pairJ hWin (canon γ (unitField γ c.disk.1) (area (c.disk, c.target)) (mk1 c.target))

theorem measurable_rd (γ : ℝ) (t : ℝ≥0) : Measurable fun e : E => rd γ e t :=
  measurable_read t 0 ((LQGMetric.measurableEmbedding_pairJ hWin).measurable.comp (measurable_canon1 γ))

theorem rd_some {e : E} {t : ℝ≥0} {c : Component S05.D} (hc : e.remaining t = some c) (h : ‖c.target‖ = 1) :
    rd γ e t = pairJ hWin (canonD γ (c.disk, c.target)) := by
  unfold rd; rw [hc]; simp only [Option.elim_some, mk1_eq h]; rfl

variable (h : S04.Subcritical γ) (hAF : ∀ k ∈ A, Fine γ k)
include h hAF

/-- The remaining disk is good. -/
theorem Sample.good (H : Sample γ A p) {t : ℝ≥0} {c : Component S05.D} (hc : (pinchRun γ p.1 p.2).remaining t = some c) : GoodD (c.disk, c.target) := by
  obtain ⟨g1, g2, g3⟩ := parent_good h hAF H.par
  have K := H.data hc
  obtain ⟨u1, u2⟩ := K.sub H.tame
  have e : area (c.disk, c.target) = _ := (congrArg (fun d : S04.DiskState => (d.2.1 : Measure ℂ)) K.disk).trans (area_pulled h p.1.1.1 g1 K.isChart u2)
  have hm : AEMeasurable (inverseChart c.chart) ((parentArea γ (unitField γ p.1.1.1)).restrict (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t))) :=
    (inverse_diff K.isChart).continuousOn.aemeasurable u1.measurableSet
  refine ⟨K.unit, ?_, ?_⟩
  · rw [e, Measure.map_apply_of_aemeasurable hm Metric.isOpen_ball.measurableSet.compl, Measure.restrict_apply' u1.measurableSet]
    refine measure_mono_null (fun q hq => ?_) measure_empty
    have := (P103.inverseChart_spec K.isChart.2 hq.2).1
    rw [ball_eq] at this
    exact hq.1 this
  · rw [e, Ne, Measure.map_eq_zero_iff hm, Measure.restrict_eq_zero]
    refine g3 _ (by rw [ptsD, ← ball_eq]; exact u2) u1 ?_
    exact ⟨_, K.isChart.2.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D by rw [ball_eq]; exact Metric.mem_ball_self one_pos)⟩

theorem Sample.test (H : Sample γ A p) {t : ℝ≥0} (hs : Survives (pinchRun γ p.1 p.2) t) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    postValue (pinchRun γ p.1 p.2) t (ctest γ Φ) = Φ (rd γ (pinchRun γ p.1 p.2) t) := by
  obtain ⟨c, hc⟩ := H.rem t hs
  rw [post_elim, rd_some hc (H.data hc).unit, hc]
  exact ite_eq_left (H.good h hAF hc)

/-- Right continuity along the dyadic times. -/
theorem Sample.rd_tendsto (H : Sample γ A p) {t : ℝ≥0} (hs : Survives (pinchRun γ p.1 p.2) t) :
    Tendsto (fun N => rd γ (pinchRun γ p.1 p.2) (dyadicAbove N t)) atTop (𝓝 (rd γ (pinchRun γ p.1 p.2) t)) := by
  obtain ⟨g1, g2, g3⟩ := parent_good h hAF H.par
  have h1 : Tendsto (fun N => ((dyadicAbove N t : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) := ENNReal.tendsto_coe.2 (tendsto_dyadic t)
  obtain ⟨N0, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hs))
  rw [← tendsto_add_atTop_iff_nat N0]
  obtain ⟨c, hc⟩ := H.rem t hs
  choose cn hcn using fun n => H.rem (dyadicAbove (n + N0) t) (hN _ (Nat.le_add_left N0 n))
  have K := H.data hc
  have Kn := fun n => H.data (hcn n)
  rw [rd_some hc K.unit]
  simp only [fun n => rd_some (γ := γ) (hcn n) (Kn n).unit]
  exact pairJ_tendsto fun φ => post_tendsto h H.tame g1 g3 H.par.src H.par.tgt H.par.ne ((tendsto_add_atTop_iff_nat N0).2 (tendsto_dyadic t))
    (fun n => (lt_dyadic _ _).le) K Kn φ

/-- The remaining disk, by its canonical field and its split. -/
theorem Sample.represent (H : Sample γ A p) {t : ℝ≥0} (hs : Survives (pinchRun γ p.1 p.2) t)
    (hW : LQGMetric.pairJInv hWin (rd γ (pinchRun γ p.1 p.2) t) ∈ A) {F : MarkedD → ℝ≥0∞} (hF : MarkInvariant γ F) :
    postValue (pinchRun γ p.1 p.2) t F = F (model γ (LQGMetric.pairJInv hWin (rd γ (pinchRun γ p.1 p.2) t), (pinchRun γ p.1 p.2).lengths.val t)) := by
  have hγ := P90.sub_mem h
  obtain ⟨c, hc⟩ := H.rem t hs
  have K := H.data hc
  obtain ⟨-, -, -, r1, r2, r3⟩ := H.read t c hc
  obtain ⟨s1, s2⟩ := H.split h.2.ne hc
  rw [rd_some hc K.unit, LQGMetric.pairJInv_pairJ] at hW ⊢
  have hd : ((c.disk, c.target) : MarkedD).1.1 = diskState γ (chg γ quantumStrip (c.chart ∘ compactify) (unitField γ p.1.1.1)) := K.disk
  obtain ⟨g, k1, -⟩ := canon_moved hd r2
  have hfine := (fine_moved hγ g _).1 (hAF _ (k1 ▸ hW))
  rw [post_elim, hc]
  exact (rep h hd hfine r1 r2 r3 s1 s2).2 F hF

end CriticalFK.P104
