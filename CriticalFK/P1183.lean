import CriticalFK.P1183Record
import CriticalFK.P1183Trace
import CriticalFK.P1183Harm
import CriticalFK.P1063Walls
import CriticalFK.P201Window
import CriticalFK.P206SideFullKernel
import CriticalFK.P202OneLayer
import IGBlueprint.Lib.N4_1NoiseTransport

/-! P1183: **the fixed parent moves to a bounded chart** (`CriticalFK.P1081.Gap4`),
with the field, the whole record and the failure observation. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1183
open S10 P801 P1081 IGBlueprint.Lib IGBlueprint.Lib.SphereTopology LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal (distPullback measurable_distPullback
  integral_mul_confPushTest)

section Geometry
variable {a : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (ha : pt a ∉ closure (W.side s))

theorem inf_points {W₂ : S10.Wall} (h2 : W₂.Valid) (hW : W.Valid) (s t : Side) (w : ℂ)
    (hw : w ≠ 0) : w ∈ points (sideWindow (mv a W) s ⊓ sideWindow (mv a W₂) t) ↔
      bk a w ∈ points (sideWindow W s ⊓ sideWindow W₂ t) :=
  and_congr (mv_points a hW s hw) (mv_points a h2 t hw)

/-- The variances in the two charts agree on tests off the origin. -/
theorem green_push {A A' : Window} (hAU : A ≤ sideWindow W s)
    (hA : ∀ w, w ≠ 0 → (w ∈ points A' ↔ bk a w ∈ points A))
    (hA' : A' ≤ sideWindow (mv a W) s) (χ : Test (punct (sideWindow (mv a W) s))) :
    greenCov (points A) (confPushTest (bij hW ha) χ) (confPushTest (bij hW ha) χ) =
      greenCov (points A') χ χ := by
  have h0 : (0 : ℂ) ∉ tsupport χ := fun h => (χ.tsupport_subset h).2 rfl
  rw [N21_2.greenCov_remove_point (V := points A') A'.isOpen 0 χ χ h0 h0]
  refine N4_1.greenCov_subdomain_transport (bij hW ha) (fun w hw => ⟨hA' hw.1, hw.2⟩)
    (A'.isOpen.sdiff isClosed_singleton) A.isOpen ?_ χ χ
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact (hA w hw.2).1 hw.1
  · obtain ⟨w, hw, rfl⟩ := (bij hW ha).2.surjOn (hAU hz)
    exact ⟨w, ⟨(hA w hw.2).2 hz, hw.2⟩, rfl⟩

end Geometry

section Sample
variable (D : SphereSample) {a : ℂ} (ha : pt a ∉ closure (D.wall.side D.side))

include ha in
theorem bd : Bornology.IsBounded (points (sideWindow (mv a D.wall) D.side)) :=
  (mv_bounded D.valid ha).2

/-- The field in the new chart, off the origin. -/
def fk (ω : D.Ω) : Fld (punct (sideWindow (mv a D.wall) D.side)) :=
  distPullback (bij D.valid ha) (D.h ω)

theorem measurable_fk : Measurable (fk D ha) :=
  (measurable_distPullback (bij D.valid ha)).comp D.measurable_h

theorem fk_char (χ : Test (punct (sideWindow (mv a D.wall) D.side))) :
    ∫ ω, cis (fk D ha ω χ) ∂D.P = charGaussian (∫ z, D.c * χ z)
      (greenCov (points (sideWindow (mv a D.wall) D.side)) χ χ) := by
  have h1 := integral_map (μ := D.P) D.measurable_h.aemeasurable
    (meas_cis (confPushTest (bij D.valid ha) χ)).aestronglyMeasurable
  rw [D.law_h, P202.gff_char_const (P206.side_admissible D.valid D.side),
    green_push D.valid ha le_rfl (fun w hw => mv_points a D.valid D.side hw) le_rfl,
    ← integral_const_mul,
    integral_mul_confPushTest (bij D.valid ha) χ (fun _ => D.c)] at h1
  exact h1.symm

/-- **The sample in the bounded chart**, on the same probability space. -/
def smp : SphereSample where
  Ω := D.Ω
  mΩ := D.mΩ
  P := D.P
  probability := D.probability
  wall := mv a D.wall
  valid := mv_valid a D.valid
  side := D.side
  c := D.c
  h := fun ω => ext (bd D ha) D.c (fk D ha ω)
  measurable_h := (measurable_ext _ _).comp (measurable_fk D ha)
  law_h := law_ext _ _ (measurable_fk D ha) (fk_char D ha)

end Sample

theorem abs_of_bounds {σ x c e : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : 0 ≤ σ * (x - c))
    (h2 : σ * (x - c) ≤ σ * (e - c)) : |x| ≤ |c| + |e - c| := by
  have h3 : |x - c| ≤ |e - c| := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at h1 h2
      rw [one_mul] at h2
      rw [abs_of_nonneg h1]; exact h2.trans (le_abs_self _)
    · rw [abs_of_nonpos (by linarith)]
      have := neg_le_abs (e - c)
      linarith
  have h4 := abs_add_le c (x - c)
  rw [add_sub_cancel] at h4
  linarith

/-- **The whole record in the bounded chart.** -/
theorem record_push (D : SphereSample) (M : SphereIntersection D) (hpos : 0 < D.P M.G)
    {a : ℂ} (ha : pt a ∉ closure (D.wall.side D.side)) :
    ∃ M' : SphereIntersection (smp D ha), M'.G = M.G := by
  have hb := bd D ha
  set hS := bij D.valid ha with hSd
  have hF := M.full
  let U' : Window := sideWindow (mv a D.wall) D.side
  let O' : D.Ω → Window := fun ω => U' ⊓ sideWindow (mv a (M.other ω)) M.side
  let h' : D.Ω → Fld U' := fun ω => ext hb D.c (fk D ha ω)
  let g₀ : D.Ω → Fld (punct U') := fun ω => distPullback hS (M.g ω)
  have mo : Measurable[M.record] fun ω => mv a (M.other ω) :=
    (P1063.measurable_mapWall (toPole a)).comp M.measurable_other
  have om : Measurable[M.record] O' :=
    P201.meas_inf.comp (measurable_const.prodMk ((P206.measurable_sideWindow M.side).comp mo))
  have hA : ∀ ω, (M.other ω).Valid → ∀ w, w ≠ 0 → (w ∈ points (O' ω) ↔
      bk a w ∈ points (D.U ⊓ sideWindow (M.other ω) M.side)) := fun ω hv =>
    inf_points hv D.valid D.side M.side
  have hr := ext_ae hb D.c (measurable_fk D ha) (fk_char D ha)
  obtain ⟨g', hfull, hlim, hres⟩ := exists_record (P := D.P) (U := U') (G := M.G)
    (h := h') (g := g₀) (O := O') (ns := sub hb D.c) hF.le hb hF.success hpos.ne'
    ((measurable_ext hb D.c).comp (measurable_fk D ha)) ((measurable_distPullback hS).comp hF.gm) om
    (fun ω => inf_le_left) (sub_mono hb D.c)
    (ext_lim hb D.c (measurable_fk D ha) (fk_char D ha)) fun E hE hEG χ => by
      have e1 : ∫ ω in E, cis (h' ω (up χ)) ∂D.P =
          ∫ ω in E, cis (D.h ω (confPushTest hS χ)) ∂D.P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hr] with ω hω
        have : h' ω (up χ) = D.h ω (confPushTest hS χ) := by
          refine (restrict_apply (h' ω) χ).symm.trans ?_
          exact congrArg (fun T : Fld (punct U') => T χ) hω
        rw [this]
      rw [e1, hF.cond E hE hEG]
      refine integral_congr_ae ((ae_restrict_iff' (hF.le _ hE)).2 ?_)
      filter_upwards [M.valid] with ω hv hω
      have := green_push D.valid ha (A := D.U ⊓ sideWindow (M.other ω) M.side) (A' := O' ω)
        inf_le_left (hA ω (hv (hEG hω))) inf_le_left χ
      rw [← hSd] at this
      show charGaussian _ _ = charGaussian _ _
      rw [this]
      rfl
  have hall : ∀ᵐ ω ∂D.P, ∀ n j, ω ∈ M.G → Tendsto (fun k => g₀ ω
      (cut (sub hb D.c (asTest U' (comb (dsk n) j)) k) (asTest U' (comb (dsk n) j)))) atTop
      (𝓝 (g' ω (asTest U' (comb (dsk n) j)))) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => hlim _
  have hbd : ∀ᵐ ω ∂D.P, ω ∈ M.G → ∀ z ∈ points (D.U ⊓ sideWindow (M.other ω) M.side),
      |M.v ω z| ≤ |D.c| + |M.e ω - D.c| := by
    filter_upwards [M.bounds] with ω h hω z hz
    exact abs_of_bounds M.sign ((h hω).2 z hz).1 ((h hω).2 z hz).2
  have hside : ∀ ω, (M.other ω).Valid →
      (mv a (M.other ω)).side M.side = toPole a '' (M.other ω).side M.side :=
    fun ω hv => mv_side a hv M.side
  have hQ : (smp D ha).Q = toPole a '' D.Q := mv_side a D.valid D.side
  refine ⟨{
    record := M.record
    G := M.G
    other := fun ω => mv a (M.other ω)
    side := M.side
    e := M.e
    g := g'
    v := fun ω => vx a (M.v ω)
    σ := M.σ
    sign := M.sign
    measurable_other := mo
    measurable_e := M.measurable_e
    full := hfull
    failure_record := ?_
    valid := ?_
    mean := ?_
    bounds := ?_
    trace := ?_
    arc := ?_
    not_contained := ?_ }, rfl⟩
  · have hΦ : Measurable fun T : Fld D.U => ext hb D.c (distPullback hS T) :=
      (measurable_ext hb D.c).comp (measurable_distPullback hS)
    have h1 : Measurable[M.record] fun ω => if ω ∈ M.G then (0 : Fld U') else
        ext hb D.c (distPullback hS (if ω ∈ M.G then 0 else D.h ω)) :=
      Measurable.ite hF.success
      (measurable_const (a := (0 : Fld U'))) (hΦ.comp M.failure_record)
    refine Eq.subst (motive := fun f : D.Ω → Fld U' => Measurable[M.record] f) ?_ h1
    funext ω
    by_cases hω : ω ∈ M.G
    · exact (ite_eq_left hω).trans (ite_eq_left hω).symm
    · refine (ite_eq_right hω).trans (Eq.trans ?_ (ite_eq_right hω).symm)
      exact congrArg (fun T => ext hb D.c (distPullback hS T)) (ite_eq_right hω)
  · filter_upwards [M.valid] with ω h hω using mv_valid a (h hω)
  · filter_upwards [M.valid, M.mean, hbd, hall, hres] with ω h1 h2 h3 h4 h5 hω
    have hh := vx_harm (hA ω (h1 hω)) (h2 hω).1 (h3 hω)
    refine ⟨hh, fun φ hφ => ?_⟩
    exact mean_push hS (hA ω (h1 hω)) inf_le_left (h2 hω).2
      (fun w hw => (hh w hw).1.continuousAt.continuousWithinAt) (h5 hω) (sub_mono hb D.c)
      (fun n j => h4 n j hω) φ hφ
  · filter_upwards [M.valid, M.mean, hbd, M.bounds] with ω h1 h2 h3 h4 hω
    refine ⟨(h4 hω).1, ?_⟩
    have hc : Continuous fun x : ℝ => M.σ * (x - D.c) := by fun_prop
    have hC : IsClosed {x : ℝ | 0 ≤ M.σ * (x - D.c) ∧ M.σ * (x - D.c) ≤ M.σ * (M.e ω - D.c)} :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    exact vx_mem (hA ω (h1 hω)) (h2 hω).1 (h3 hω) hC (h4 hω).2
  · filter_upwards [M.valid, M.trace, hres] with ω h1 h2 h3 hω
    rw [hside ω (h1 hω), hQ]
    exact trace_push D.valid ha (h3 hω) (h2 hω)
  · filter_upwards [M.valid, M.arc] with ω h1 h2 hω
    rw [hside ω (h1 hω), hQ]
    exact arc_push a (h2 hω)
  · filter_upwards [M.valid, M.not_contained] with ω h1 h2 hω
    rw [hside ω (h1 hω), hQ, image_subset_image_iff (toPole a).injective]
    exact h2 hω

/-- **The fixed parent can be assumed bounded.** -/
theorem Gap4_of : CriticalFK.P1081.Gap4 := by
  intro D M hpos
  obtain ⟨a, ha⟩ := exists_pole D.valid D.side
  obtain ⟨M', hM'⟩ := record_push D M hpos ha
  refine ⟨smp D ha, M', mv_bounded D.valid ha, (mv_onSphere D.valid ha).symm, ?_⟩
  rw [hM']
  exact hpos

end CriticalFK.P1183
