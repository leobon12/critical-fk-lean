import CriticalFK.P1816Colour
import CriticalFK.P1816Pair
import CriticalFK.P1816Scalar
import CriticalFK.P1699Glued

/-! P1816: what the embedded sphere of P1699 shows in the chart `marks`: the record read from three free marks, its height. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1816
open ST3 S08 S48 P495 I01 P1637 P1699

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

def toTarget (d : DecoratedPalmPoint) (h : ℝ) : MarkedTarget := ((d.1, d.2.1), (d.2.2.1, d.2.2.2), h)

theorem toTarget_measurable : Measurable fun q : DecoratedPalmPoint × ℝ => toTarget q.1 q.2 := by unfold toTarget; fun_prop

/-- What the chart `marks` shows of an embedded sphere. -/
theorem shown_face (E : EmbeddedPart) : shown E = (faceOf .marks E).1 := by
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
  exact decide_eq_decide.2 (by simp [chartBlue, markBlue])

theorem height_measurable : Measurable fun v : ℝ × CutRecord × ℝ => heightOf v.1 v.2.1 := by
  have l1 : Measurable fun v : ℝ × CutRecord × ℝ => v.1 := by fun_prop
  have l2 : Measurable fun v : ℝ × CutRecord × ℝ => v.2.1.2.1.1.1 := by fun_prop
  exact (Real.measurable_log.comp l1).sub (Real.measurable_log.comp l2)

/-- One record, common length u: the free marks read it. -/
def reading (f : MarkedTarget → ℝ≥0∞) (v : ℝ × CutRecord × ℝ) : ℝ≥0∞ :=
  ∫⁻ n, f (toTarget (frameOf 0 v.2.1.1 n) (heightOf v.1 v.2.1)) ∂P782.palmMarks v.2.1.1

theorem reading_measurable {f : MarkedTarget → ℝ≥0∞} (hf : Measurable f) : Measurable (reading f) := by
  have m1 : Measurable fun w : (ℝ × CutRecord × ℝ) × Marks => toTarget (frameOf 0 w.1.2.1.1 w.2) (heightOf w.1.1 w.1.2.1) :=
    toTarget_measurable.comp (((frameOf_measurable 0).comp (by fun_prop : Measurable fun w : (ℝ × CutRecord × ℝ) × Marks =>
      (w.1.2.1.1, w.2))).prodMk (height_measurable.comp measurable_fst))
  exact (hf.comp m1).lintegral_kernel_prod_right' (κ := P782.palmMarks.comap (fun v : ℝ × CutRecord × ℝ => v.2.1.1) (by fun_prop))

/-- One sphere, frame with red third mark: the free marks read the sphere itself. -/
theorem fibre_shown {x : DecoratedPalmPoint} (hx : PalmGood x) (h : ℝ) {K : S12.Address → Set ST1.Sphere} (hK : ∀ A, IsClosed (K A))
    {f : MarkedTarget → ℝ≥0∞} (hf : Measurable f) : ∀ᵐ p ∂redMarks x, ∫⁻ m, f (shown (P1637.framed x h K p m)) ∂P782.palmMarks (P623.movedPalm x p) =
      ∫⁻ n, f (toTarget (frameOf 0 x n) h) ∂P782.palmMarks x := by
  have ha : redProb x ≠ 0 := by rw [redProb_eq]; exact (hx.sides _).ne'
  have hS : MeasurableSet {p : Marks | p 2 ∈ redSide x} := measurable_prodMk_left P1699.redSet_measurable
  have hred : ∀ᵐ p ∂redMarks x, p 2 ∈ redSide x := (red_ae ha hS).2 (ae_of_all _ fun p hp => hp)
  have hd : ∀ᵐ p ∂redMarks x, ST2.DistinctMarks p := (red_ac x).ae_le hx.distinct
  filter_upwards [hd, hred] with p hp hr
  have hc : Measurable (P1637.readIn p) :=
    measurable_pi_iff.2 fun i => (ST2.normalizingMap p).symm.continuous.measurable.comp (measurable_pi_apply i)
  have ek : P782.palmMarks (P623.movedPalm x p) = (P782.palmMarks x).map (P1637.readIn p) := by
    change ST2.threeAreaMarks ((ST2.resampledState x.1 p).2 : Measure Sphere) = _
    rw [P49.resampledState_area, P49.threeAreaMarks_map]; rfl
  have mf : Measurable fun m : Marks => P1637.framed x h K p m := by unfold P1637.framed; fun_prop
  rw [ek]
  refine (lintegral_map ((hf.comp shown_measurable).comp mf) hc).trans (lintegral_congr_ae (hx.distinct.mono fun n hn => ?_))
  simp only [Function.comp, shown_face, P1637.seen_marks hx.simple hx.planar h hK hp hr hn]
  rfl

/-- **One pair of fans.** -/
theorem embedK_shown {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ] (h : IsFan Φ) (h0 : Φ.start = none) {q : Core Z}
    (hs : ∀ s a, P660.GoodStep T (Φ.node (q.2.2 s) a)) (hk : ∀ s a, Φ.path (q.2.2 s) a ∈ P660.RankSet)
    (hq : ∀ᵐ x ∂κ (rootsOf Φ q), PalmGood x.1.1) {f : MarkedTarget → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ E, f (shown E) ∂embedK κ h h0 q = ∫⁻ x, reading f (q.2.1, x) ∂κ (rootsOf Φ q) := by
  have hF : Measurable fun E => f (shown E) := hf.comp shown_measurable
  have hb : Measurable fun v : Draw × Marks => body Φ q v.1 v.2 := (body_measurable h).comp (measurable_prodMk_left (x := q))
  have n1 : Measurable fun a : Draw => ∫⁻ m, f (shown (body Φ q a m)) ∂lastMarks a := (hF.comp hb).lintegral_kernel_prod_right'
  rw [embedK_lintegral κ h h0 q hF]
  refine (drawK_lintegral κ _ n1).trans (lintegral_congr_ae (hq.mono fun x hx => ?_))
  have e2 : ∀ᵐ p ∂redMarks x.1.1, ∫⁻ m, f (shown (body Φ q (x, p) m)) ∂lastMarks (x, p) = reading f (q.2.1, x) :=
    (fibre_shown hx (heightOf q.2.1 x.1) (cellsOf_closed hs x.1) hf).mono fun p hp => by
      simp only [body_framed hs hk]; exact hp
  exact (lintegral_congr_ae e2).trans (by rw [lintegral_const, measure_univ, mul_one])

/-- **All pairs of fans**: common length and record are independent. -/
theorem core_shown {ρ : Measure (CutRecord × ℝ)} [IsProbabilityMeasure ρ] {κ : Kernel (LoopDisk × LoopDisk) (CutRecord × ℝ)} [IsMarkovKernel κ]
    (hκ : twoDisks ⊗ₘ κ = ρ.map fun x => (diskPair x, x)) (hg : ∀ᵐ x ∂ρ, PalmGood x.1.1) (h : IsFan Φ) (h0 : Φ.start = none)
    {f : MarkedTarget → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f (shown s.2) ∂(coreLaw Φ ⊗ₘ embedK κ h h0) = ∫⁻ u, ∫⁻ x, reading f (u, x) ∂ρ ∂mixedLength := by
  have hp := coreLaw_prob h
  have h2 := P1361.mixedLength_prob
  have mR := reading_measurable hf
  have mr := rootsOf_measurable h h0
  have mF : Measurable fun s : Core Z × EmbeddedPart => f (shown s.2) := hf.comp (shown_measurable.comp measurable_snd)
  rw [Measure.lintegral_compProd mF]
  have hq := fibre_ae hκ hg
  rw [← roots_law h h0] at hq
  have e1 : ∀ᵐ q ∂coreLaw Φ, ∫⁻ E, f (shown E) ∂embedK κ h h0 q = ∫⁻ x, reading f (q.2.1, x) ∂κ (rootsOf Φ q) := by
    filter_upwards [ae_of_ae_map mr.aemeasurable hq, fans_both h (P660.fan_good h),
      fans_both h ((P908.paths_ae h).mono fun z hz a => (hz a).2)] with q a1 a2 a3 using embedK_shown h h0 a2 a3 a1 hf
  refine (lintegral_congr_ae e1).trans ?_
  let F : ℝ × (LoopDisk × LoopDisk) → ℝ≥0∞ := fun v => ∫⁻ x, reading f (v.1, x) ∂κ v.2
  have hF : Measurable F := by
    have : Measurable fun w : (ℝ × (LoopDisk × LoopDisk)) × (CutRecord × ℝ) => reading f (w.1.1, w.2) :=
      mR.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact this.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
  have m : Measurable fun q : Core Z => (q.2.1, rootsOf Φ q) := (by fun_prop : Measurable fun q : Core Z => q.2.1).prodMk mr
  calc _ = ∫⁻ q, F (q.2.1, rootsOf Φ q) ∂coreLaw Φ := rfl
    _ = ∫⁻ v, F v ∂mixedLength.prod twoDisks := by rw [← core_law h h0, lintegral_map hF m]
    _ = ∫⁻ u, ∫⁻ y, F (u, y) ∂twoDisks ∂mixedLength := lintegral_prod _ hF.aemeasurable
    _ = _ := lintegral_congr fun u => pair_lintegral hκ (mR.comp measurable_prodMk_left)

end CriticalFK.P1816
#print axioms CriticalFK.P1816.core_shown
