import CriticalFK.P100Joint
import CriticalFK.P100Same
import CriticalFK.P100Signs
import CriticalFK.P104Meas

/-! A test on a disk with a branch agrees with the test on the translated strip with the scaled branch;
tests are measurable functions of the exploration. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open P110 (tra)

variable {γ : ℝ} {B : Set HField} {T W : Set S04.StripField} {t : ℝ≥0} {d : MarkedD}

/-- the time factor of a translation -/
def cc (v : ℝ) : ℝ≥0 := (Real.exp v ^ 2).toNNReal
theorem cc_pos (v : ℝ) : 0 < cc v := Real.toNNReal_pos.2 (by positivity)
theorem log_cc (v : ℝ) : Real.log (Real.sqrt (cc v)) = v := by
  unfold cc
  rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq (Real.exp_pos v).le, Real.log_exp]

theorem link_rel (hB : Nice γ B) (hd : P112.Marks d) {κ : ℝ} {b : BranchSample} (hc : Conv κ b) (hf : Fine2 (branchGeometry κ b)) (v : ℝ)
    (P : Pair γ B T t (tra γ v (flat γ d)) (branchGeometry κ (scaleB (cc v) b))) :
    ∃ A, Rel γ B A (cc v) d (fieldParent (tra γ v (flat γ d))) (branchGeometry κ b) (branchGeometry κ (scaleB (cc v) b)) := by
  obtain ⟨A, k⟩ := cov_flat γ hd v
  exact ⟨A, Rel.mk' hB k (geo_scale (cc_pos v) hc) hf P.fine P.good⟩

/-- **The test on a disk and on its translated strip.** -/
theorem link_test (h : Subcritical γ) (hB : Nice γ B) (Z : Zone γ B T W) (hd : P112.Marks d) {κ : ℝ} {b : BranchSample}
    (hc : Conv κ b) (hf : Fine2 (branchGeometry κ b)) (v : ℝ) (P : Pair γ B T t (tra γ v (flat γ d)) (branchGeometry κ (scaleB (cc v) b)))
    {F : CutConfiguration → MarkedD → ℝ≥0∞} (hF : Inv2 γ F) :
    test γ t F d (branchGeometry κ b) = test γ t F (fieldParent (tra γ v (flat γ d))) (branchGeometry κ (scaleB (cc v) b)) := by
  obtain ⟨A, r⟩ := link_rel hB hd hc hf v P
  refine test_same h hB r hF fun hs => ?_
  rw [rest_strip _ P.fine.gen]
  exact Z.good _ (P.rem hs)

/-- **The remaining strip after a translation.** -/
theorem link_rem (h : Subcritical γ) (hB : Nice γ B) (k : S04.StripField) {κ : ℝ} {b : BranchSample}
    (hc : Conv κ b) (hf : Fine2 (branchGeometry κ b)) (v : ℝ) (P : Pair γ B T t (tra γ v k) (branchGeometry κ (scaleB (cc v) b))) :
    remainingStrip γ (tra γ v k) (branchGeometry κ (scaleB (cc v) b)) t = tra γ v (remainingStrip γ k (branchGeometry κ b) t) := by
  have e : flat γ (fieldParent k) = k := flat_strip k
  have P' := P
  rw [← e] at P'
  obtain ⟨A, r⟩ := link_rel hB (strip_marks k) hc hf v P'
  rw [e] at r
  have := rest_cov r.cov r.scl hf.gen P.fine.gen (completeAt γ (fieldParent (tra γ v k)) (branchGeometry κ (scaleB (cc v) b)) t)
  rw [← r.complete h hB t, rest_strip _ P.fine.gen, rest_strip _ hf.gen, log_cc] at this
  exact this

/-! ### Measurability -/

theorem measurable_cutAtom : Measurable (cutAtom : PinchDisk S05.D → CutAtom) := by
  have h : Measurable fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive, c.perimeter, c.root, c.chart, c.prime, c.boundary) :=
    comap_measurable _
  have h2 : Measurable fun c : PinchDisk S05.D => (c.time : ℝ) := measurable_subtype_coe.comp h.snd.fst
  exact h2.prodMk (h.snd.snd.fst.prodMk (h.snd.snd.snd.fst.prodMk (h.snd.snd.snd.snd.fst.prodMk h.fst)))

theorem measurable_cutTime : Measurable fun c : PinchDisk S05.D => c.time := by
  have h : Measurable fun c : PinchDisk S05.D => (c.disk, c.time, c.side, c.positive, c.perimeter, c.root, c.chart, c.prime, c.boundary) :=
    comap_measurable _
  exact h.snd.fst

theorem measurable_observed (t : ℝ≥0) : Measurable fun e : E => observedCuts e t := by
  refine Measure.measurable_of_measurable_coe _ fun S mS => ?_
  have e : (fun e : E => observedCuts e t S) = fun e : E => ∑' n, (e.offspring n).elim 0
      (fun c => if c.time ≤ t then S.indicator (1 : CutAtom → ℝ≥0∞) (cutAtom c) else 0) := by
    funext e
    unfold observedCuts
    rw [Measure.sum_apply _ mS]
    refine tsum_congr fun n => ?_
    cases e.offspring n with
    | none => rfl
    | some c =>
      simp only [Option.elim_some]
      split_ifs
      · exact Measure.dirac_apply' _ mS
      · rfl
  rw [e]
  refine Measurable.ennreal_tsum fun n => ?_
  refine (MoT.S06P1.measurable_elim (0 : ℝ≥0∞) ?_).comp (P114.measurable_offspring n)
  exact Measurable.ite (measurable_cutTime measurableSet_Iic) ((measurable_one.indicator mS).comp measurable_cutAtom) measurable_const

/-- a test as a function of the exploration -/
def readTest (t : ℝ≥0) (F : CutConfiguration → MarkedD → ℝ≥0∞) (e : E) : ℝ≥0∞ :=
  (e.remaining t).elim 0 fun c => F (observedCuts e t) (c.disk, c.target)

theorem measurable_readTest (t : ℝ≥0) {F : CutConfiguration → MarkedD → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    Measurable (readTest t F) := by
  have h1 : Measurable fun e : E => (e.remaining t).elim (none : Option MarkedD) fun c => some (c.disk, c.target) :=
    P104.measurable_read t none measurable_some
  have h2 : Measurable fun q : CutConfiguration × Option MarkedD => q.2.elim 0 (F q.1) := by
    let x0 : MarkedD := fieldParent 0
    have g1 : Measurable fun q : CutConfiguration × Option MarkedD => (q.1, q.2.elim x0 id) :=
      measurable_fst.prodMk ((MoT.S06P1.measurable_elim x0 measurable_id).comp measurable_snd)
    have g2 : Measurable fun q : CutConfiguration × Option MarkedD => q.2.elim (0 : ℝ≥0∞) fun _ => 1 :=
      (MoT.S06P1.measurable_elim (0 : ℝ≥0∞) (f := fun _ : MarkedD => (1 : ℝ≥0∞)) measurable_const).comp measurable_snd
    convert g2.mul (hF.comp g1) using 1
    funext q
    rcases q with ⟨C, _ | x⟩ <;> simp [Function.uncurry]
  have := h2.comp ((measurable_observed t).prodMk h1)
  convert this using 1
  funext e
  unfold readTest
  simp only [Function.comp]
  cases e.remaining t <;> rfl

theorem test_read (γ : ℝ) (t : ℝ≥0) (F : CutConfiguration → MarkedD → ℝ≥0∞) (d : MarkedD) (g : Geometry) :
    test γ t F d g = readTest t F (pinchRun γ d g) := by
  unfold test readTest
  show _ = (if (t : ℝ≥0∞) < duration γ d g then some (stateAt γ d g (completeAt γ d g t)) else none).elim _ _
  by_cases hs : Survives (pinchRun γ d g) t
  · rw [indicator_of_mem (show (d, g) ∈ _ from hs), ite_eq_left (show (t : ℝ≥0∞) < duration γ d g from hs)]; rfl
  · rw [indicator_of_notMem (show (d, g) ∉ _ from hs), ite_eq_right (show ¬ (t : ℝ≥0∞) < duration γ d g from hs)]; rfl

end CriticalFK.P100
#print axioms CriticalFK.P100.link_test
#print axioms CriticalFK.P100.link_rem
#print axioms CriticalFK.P100.test_read
#print axioms CriticalFK.P100.measurable_readTest
