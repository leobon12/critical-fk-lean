import CriticalFK.P25Push
import IGBlueprint.Lib.N34_4OfChordMeas
import MoT.S12GB

/-! P25, existence: the harmonic measure of a ray falls when the cell gets smaller. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint InteractingSLE
open scoped ENNReal
namespace CriticalFK.P25

/-- A bounded harmonic function with nonnegative boundary values is nonnegative. -/
theorem bhe_nonneg {u : ℂ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    (hu : InnerProductSpace.HarmonicOnNhd u H) {C : ℝ} (hC : ∀ z ∈ H, |u z| ≤ C)
    (hl : ∀ x : ℝ, x ∉ S → Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (g x)))
    (hgc : ∀ x, x ∉ S → ContinuousAt g x) (hg0 : ∀ x, x ∉ S → 0 ≤ g x) {z : ℂ} (hz : z ∈ H) :
    0 ≤ u z := by
  have hSae : ∀ᵐ x : ℝ, x ∉ S := by
    rw [ae_iff]; simpa using hS.measure_zero volume
  have hgm : AEStronglyMeasurable g (volume : Measure ℝ) := by
    have h1 : ContinuousOn g Sᶜ := fun x hx => (hgc x hx).continuousWithinAt
    have h2 := h1.aestronglyMeasurable (μ := volume) hS.measurableSet.compl
    have h3 : (volume : Measure ℝ).restrict Sᶜ = volume := Measure.restrict_eq_self_of_ae_mem hSae
    rwa [h3] at h2
  have hgC : ∀ᵐ x : ℝ, ‖g x‖ ≤ C := by
    filter_upwards [hSae] with x hx
    have hne : (𝓝[H] (x : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      have h1 : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0
      rw [h1]; simp
    refine le_of_tendsto ((hl x hx).norm) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using hC w hw
  have hLp : MemLp g ∞ (volume : Measure ℝ) := memLp_top_of_bound hgm C hgC
  set φ : Lp ℝ ∞ (volume : Measure ℝ) := hLp.toLp g
  have hφ : ⇑φ =ᵐ[volume] g := hLp.coeFn_toLp
  have hv : InteractingSLE.IsBoundedHarmonicExtension g S (poissonIntegralH φ) :=
    ⟨harmonicOnNhd_poissonIntegralH φ, ⟨‖φ‖, fun z hz => abs_poissonIntegralH_le φ hz⟩,
      fun x hx => tendsto_poissonIntegralH hφ (hgc x hx)⟩
  have hu' : InteractingSLE.IsBoundedHarmonicExtension g S u := ⟨hu, ⟨C, hC⟩, hl⟩
  rw [InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension hS hv hu' hz]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hφ, hSae] with x h1 h2
  rw [h1]
  exact mul_nonneg (poissonKernelH_pos hz x).le (hg0 x h2)

theorem closure_H : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOf_lt_im 0

/-- The argument is continuous in the closed half-plane without the origin. -/
theorem arg_cont {y : ℂ} (hy : 0 ≤ y.im) (h0 : y ≠ 0) :
    ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} y := by
  by_cases h : y ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    refine Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne h.1 fun h1 => ?_) h.2
    exact h0 (Complex.ext h1 h.2)

theorem mem_closure_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half :=
  Lib.N34_4.OfChordMeas.pt_mem_cl (by rw [closure_H]; exact hz)

theorem im_of_mem {z : ℂ} (hz : pt z ∈ closure half) : 0 ≤ z.im := by
  have h : z ∈ closure H := (MoT.S12G.closure_points (U := hWin)).2 hz
  rwa [closure_H] at h

theorem Gd.maps_cl {f : SphereMap} (hf : Gd f) : MapsTo f (closure half) (closure half) := fun x hx =>
  (closure_mono (image_subset_iff.2 hf.maps) : closure (f '' half) ⊆ closure half)
    (hf.cont.image_closure ⟨x, hx, rfl⟩)

/-- The data at a boundary point which is not sent to `∞`. -/
theorem chart_bdry {f : SphereMap} (hf : Gd f) {z : ℂ} (hz : 0 ≤ z.im) (h1 : f (pt z) ≠ pole) :
    f (pt z) = pt (localCoord f z) ∧ 0 ≤ (localCoord f z).im ∧
      ContinuousWithinAt (localCoord f) {z : ℂ | 0 ≤ z.im} z := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have hw' : f (pt z) = pt w := hw.symm
  have e : localCoord f z = w := congrArg value hw'
  refine ⟨by rw [e, hw'], ?_, ?_⟩
  · rw [e]; exact im_of_mem (hw' ▸ hf.maps_cl (mem_closure_half hz))
  · have hv : ContinuousAt value (pt w) := OnePoint.continuousAt_coe.2 continuousAt_id
    have h2 : ContinuousWithinAt (fun z => f (pt z)) {z : ℂ | 0 ≤ z.im} z :=
      (hf.cont _ (mem_closure_half hz)).comp OnePoint.continuous_coe.continuousWithinAt
        fun z hz => mem_closure_half hz
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => f (pt z))
      (by show ContinuousAt value (f (pt z)); rw [hw']; exact hv) h2

theorem coord_im {f : SphereMap} (hf : Gd f) {z : ℂ} (hz : 0 ≤ z.im) : 0 ≤ (localCoord f z).im := by
  by_cases h : f (pt z) = pole
  · have : localCoord f z = 0 := congrArg value h
    rw [this]; simp
  · exact (chart_bdry hf hz h).2.1

/-- The points of the real line which are sent to `0` or `∞`, and `0`. -/
def bad (f : SphereMap) : Set ℝ := {x | f (pt x) = pole} ∪ {x | f (pt x) = pt 0} ∪ {0}

theorem bad_finite {f : SphereMap} (hf : Gd f) : (bad f).Finite := by
  have h : ∀ p : Sph, {x : ℝ | f (pt x) = p}.Subsingleton := fun p x hx y hy => by
    have := hf.inj (mem_closure_half (z := x) (by simp)) (mem_closure_half (z := y) (by simp))
      (hx.trans hy.symm)
    exact Complex.ofReal_injective (OnePoint.coe_injective this)
  exact ((h pole).finite.union (h (pt 0)).finite).union (finite_singleton 0)

theorem arg_chart_cont {f : SphereMap} (hf : Gd f) {x : ℝ} (hx : x ∉ bad f) :
    ContinuousWithinAt (fun w => (localCoord f w).arg - w.arg) {z : ℂ | 0 ≤ z.im} x := by
  simp only [bad, mem_union, mem_ofPred_eq, mem_singleton_iff, not_or] at hx
  obtain ⟨h1, h2, h3⟩ := chart_bdry hf (z := x) (by simp) hx.1.1
  have h0 : localCoord f x ≠ 0 := fun h => hx.1.2 (by rw [h1, h])
  exact ((arg_cont h2 h0).comp h3 fun z hz => coord_im hf hz).sub
    (arg_cont (by simp) (by exact_mod_cast hx.2))

theorem H_sub : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show (0 : ℝ) < z.im from hz)

theorem arg_harm {f : SphereMap} (hf : Gd f) :
    InnerProductSpace.HarmonicOnNhd (fun w => (localCoord f w).arg - w.arg) H ∧
      InnerProductSpace.HarmonicOnNhd (fun w => w.arg - (localCoord f w).arg) H := by
  have hs : ∀ {w : ℂ}, w ∈ H → w ∈ Complex.slitPlane := fun hw =>
    Complex.mem_slitPlane_iff.2 (Or.inr (show (0 : ℝ) < _ from hw).ne')
  have h1 : DifferentiableOn ℂ (fun w => Complex.log (localCoord f w)) H :=
    hf.diff.clog fun w hw => hs (hf.coe hw).1
  have h2 : DifferentiableOn ℂ (fun w => Complex.log w) H := differentiableOn_id.clog fun w hw => hs hw
  constructor
  · intro w hw
    have h := ((h1.sub h2).analyticAt (QuantumZipper.isOpen_H.mem_nhds hw)).harmonicAt_im
    have e : (fun w => (localCoord f w).arg - w.arg) = fun z =>
        (((fun w => Complex.log (localCoord f w)) - fun w => Complex.log w) z).im := funext fun z => by
      rw [Pi.sub_apply, Complex.sub_im, Complex.log_im, Complex.log_im]
    rw [e]; exact h
  · intro w hw
    have h := ((h2.sub h1).analyticAt (QuantumZipper.isOpen_H.mem_nhds hw)).harmonicAt_im
    have e : (fun w => w.arg - (localCoord f w).arg) = fun z =>
        (((fun w => Complex.log w) - fun w => Complex.log (localCoord f w)) z).im := funext fun z => by
      rw [Pi.sub_apply, Complex.sub_im, Complex.log_im, Complex.log_im]
    rw [e]; exact h

theorem arg_bd {f : SphereMap} (hf : Gd f) {w : ℂ} (hw : w ∈ H) :
    |(localCoord f w).arg - w.arg| ≤ Real.pi := by
  have h1 := arg_mem hw
  have h2 := arg_mem (hf.coe hw).1
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Comparison of harmonic measures.** -/
theorem arg_le {f : SphereMap} (hf : Gd f) (h : ∀ x : ℝ, x < 0 → ∃ y : ℝ, y < 0 ∧ f (pt x) = pt y)
    {w : ℂ} (hw : w ∈ H) : w.arg ≤ (localCoord f w).arg := by
  have := bhe_nonneg (g := fun x : ℝ => (localCoord f x).arg - (x : ℂ).arg) (bad_finite hf) (arg_harm hf).1
    (fun z hz => arg_bd hf hz) (fun x hx => (arg_chart_cont hf hx).mono H_sub)
    (fun x hx => ?_) (fun x hx => ?_) hw
  · linarith
  · have h1 := (arg_chart_cont hf hx).comp (f := fun x : ℝ => (x : ℂ)) (s := univ)
      Complex.continuous_ofReal.continuousWithinAt fun y _ => by simp
    exact continuousWithinAt_univ _ _ |>.1 h1
  · rcases lt_trichotomy x 0 with h0 | h0 | h0
    · obtain ⟨y, hy, e⟩ := h x h0
      have : localCoord f x = y := congrArg value e
      rw [this, Complex.arg_ofReal_of_neg hy, Complex.arg_ofReal_of_neg h0, sub_self]
    · exact absurd (Or.inr h0) hx
    · rw [Complex.arg_ofReal_of_nonneg h0.le, sub_zero]
      exact Complex.arg_nonneg_iff.2 (coord_im hf (by simp))

theorem arg_ge {f : SphereMap} (hf : Gd f) (h : ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ f (pt x) = pt y)
    {w : ℂ} (hw : w ∈ H) : (localCoord f w).arg ≤ w.arg := by
  have hc : ∀ x : ℝ, x ∉ bad f →
      ContinuousWithinAt (fun w => w.arg - (localCoord f w).arg) {z : ℂ | 0 ≤ z.im} x := fun x hx =>
    (arg_chart_cont hf hx).neg.congr (fun z _ => (neg_sub _ _).symm) (neg_sub _ _).symm
  have := bhe_nonneg (g := fun x : ℝ => (x : ℂ).arg - (localCoord f x).arg) (bad_finite hf)
    (arg_harm hf).2 (fun z hz => by rw [abs_sub_comm]; exact arg_bd hf hz)
    (fun x hx => (hc x hx).mono H_sub) (fun x hx => ?_) (fun x hx => ?_) hw
  · linarith
  · have h1 := (hc x hx).comp (f := fun x : ℝ => (x : ℂ)) (s := univ)
      Complex.continuous_ofReal.continuousWithinAt fun y _ => by simp
    exact continuousWithinAt_univ _ _ |>.1 h1
  · rcases lt_trichotomy x 0 with h0 | h0 | h0
    · rw [Complex.arg_ofReal_of_neg h0]; linarith [Complex.arg_le_pi (localCoord f x)]
    · exact absurd (Or.inr h0) hx
    · obtain ⟨y, hy, e⟩ := h x h0
      have : localCoord f x = y := congrArg value e
      rw [this, Complex.arg_ofReal_of_nonneg hy.le, Complex.arg_ofReal_of_nonneg h0.le, sub_self]

end CriticalFK.P25
