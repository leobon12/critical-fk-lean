import CriticalFK.P1309Geometry

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1309
open S10 P801 P1171 P1081 P1183 IGBlueprint.Lib LQGMetric
open SupercriticalConformalCovariance (confPushTest)
open SupercriticalConformalCovariance.ZBConformal (distPullback measurable_distPullback)

theorem vx_const (a : ℂ) (e : ℝ) : vx a (fun _ => e) = fun _ => e := by
  have hl : limUnder (𝓝[≠] (0 : ℂ)) (fun _ : ℂ => e) = e :=
    tendsto_const_nhds.limUnder_eq
  funext w
  simp [vx, hl]

/-- The full record, including tests through the restored point. -/
theorem recordMove_of : RecordMove := by
  intro D a ha E e hsh hrec
  obtain ⟨𝒢, g, hR, hm⟩ := hrec
  letI : MeasurableSpace D.Ω := D.mΩ
  let U' := sideWindow (mv a D.wall) D.side
  let O' : D.Ω → Window := fun ω => cellMoved D a (E ω)
  let h' : D.Ω → Fld U' := (smp D ha).h
  let g₀ : D.Ω → Fld (punct U') := fun ω => distPullback (bij D.valid ha) (g ω)
  have om : Measurable[𝒢] O' := P201.meas_inf.comp
    (((measurable_moved a).comp hR.om).prodMk measurable_const)
  have hh : Measurable h' := (smp D ha).measurable_h
  have heq : ∀ᵐ ω ∂D.P, O' ω = moved a (E ω) :=
    hsh.mono fun ω hs => (moved_shape D ha hs).1
  have hA : ∀ᵐ ω ∂D.P, ∀ w, w ≠ 0 →
      (w ∈ points (O' ω) ↔ bk a w ∈ points (E ω)) := by
    filter_upwards [heq] with ω he w hw
    rw [he]
    exact moved_ne a (E ω) hw
  have hr := ext_ae (bd D ha) D.c (measurable_fk D ha) (fk_char D ha)
  obtain ⟨g', hfull, hlim, hres⟩ := exists_record (P := D.P) (U := U') (G := univ)
    (h := h') (g := g₀) (O := O') (ns := sub (bd D ha) D.c)
    hR.le (bd D ha) MeasurableSet.univ (by simp) hh
    ((measurable_distPullback (bij D.valid ha)).comp hR.gm) om
    (fun _ => inf_le_right) (sub_mono (bd D ha) D.c)
    (ext_lim (bd D ha) D.c (measurable_fk D ha) (fk_char D ha))
    (fun A hAm _ χ => by
      have he : ∫ ω in A, cis (h' ω (up χ)) ∂D.P =
          ∫ ω in A, cis (D.h ω (confPushTest (bij D.valid ha) χ)) ∂D.P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hr] with ω hω
        have he : h' ω (up χ) = D.h ω (confPushTest (bij D.valid ha) χ) :=
          (restrict_apply (h' ω) χ).symm.trans
            (congrArg (fun T : Fld (punct U') => T χ) hω)
        rw [he]
      rw [he, hR.cond A hAm]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hA, hR.sub] with ω hAω hsub
      have hc := green_push D.valid ha hsub hAω inf_le_right χ
      show charGaussian _ _ = charGaussian _ _
      rw [hc]
      rfl)
  have hconn : ∀ᵐ ω ∂D.P, (points (O' ω)).Nonempty →
      IsConnected (points (O' ω)) ∧ IsSimplyConnected (points (O' ω)) := by
    filter_upwards [hsh] with ω hs
    have h := moved_shape D ha hs
    change (points (cellMoved D a (E ω))).Nonempty →
      IsConnected (points (cellMoved D a (E ω))) ∧
        IsSimplyConnected (points (cellMoved D a (E ω)))
    rw [h.1]
    exact h.2
  refine ⟨⟨𝒢, g', ?_, ?_⟩, hconn⟩
  · exact ⟨hfull.le, hfull.hm, hfull.gm, hfull.om,
      hfull.sub.mono fun _ h => h trivial, fun A hA φ => hfull.cond A hA (subset_univ _) φ⟩
  · have hall : ∀ᵐ ω ∂D.P, ∀ n j, Tendsto
        (fun k => g₀ ω (cut (sub (bd D ha) D.c (asTest U' (comb (dsk n) j)) k)
          (asTest U' (comb (dsk n) j)))) atTop
        (𝓝 (g' ω (asTest U' (comb (dsk n) j)))) :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun j => (hlim _).mono fun _ h => h trivial
    filter_upwards [hm, hA, hall, hres] with ω hmω hAω hlω hrω φ hφ
    have hh := mean_push (bij D.valid ha) hAω (show O' ω ≤ U' from inf_le_right) hmω
      (by rw [vx_const]; exact continuous_const.continuousOn)
      (hrω trivial) (sub_mono (bd D ha) D.c) hlω φ hφ
    rwa [vx_const] at hh

#print axioms recordMove_of
end CriticalFK.P1309
