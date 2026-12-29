import CriticalFK.P1183

/-! P1211, 3: a full record of a fresh side, on the whole sample space, in the bounded chart
of the side. Only the record is moved; the mean may be any distribution. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1211
open S10 P801 P1081 P1183 IGBlueprint.Lib LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal (distPullback measurable_distPullback
  integral_mul_confPushTest)

variable (D : SphereSample) {a : ℂ} (ha : pt a ∉ closure (D.wall.side D.side))

/-- The bounded side. -/
abbrev bU (D : SphereSample) (a : ℂ) : Window := sideWindow (mv a D.wall) D.side

/-- What the moved mean has to do with the old one. -/
structure Moved {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (D : SphereSample) {a : ℂ}
    (ha : pt a ∉ closure (D.wall.side D.side)) (g : Ω → Fld D.U) (g' : Ω → Fld (bU D a)) : Prop where
  lim : ∀ φ, ∀ᵐ ω ∂P, Tendsto (fun n => g ω (confPushTest (bij D.valid ha)
    (cut (P1183.sub (bd D ha) D.c φ n) φ))) atTop (𝓝 (g' ω φ))
  eq : ∀ᵐ ω ∂P, ∀ χ, g' ω (up χ) = g ω (confPushTest (bij D.valid ha) χ)

/-- The record is a function of `Unit` only to keep it out of the instance search. -/
theorem push {𝒢 : Unit → MeasurableSpace D.Ω} {g : D.Ω → Fld D.U} {O O' : D.Ω → Window}
    (hF : FullRecord (mΩ := D.mΩ) (𝒢 ()) D.P D.U D.h g O) (om : Measurable[𝒢 ()] O')
    (hO' : ∀ ω, O' ω ≤ bU D a)
    (hA : ∀ᵐ ω ∂D.P, ∀ w, w ≠ 0 → (w ∈ points (O' ω) ↔ bk a w ∈ points (O ω))) :
    ∃ g' : D.Ω → Fld (bU D a), FullRecord (mΩ := D.mΩ) (𝒢 ()) D.P (bU D a) (smp D ha).h g' O' ∧
      Moved D.P D ha g g' := by
  have hb := bd D ha
  set hS := bij D.valid ha with hSd
  let h' : D.Ω → Fld (bU D a) := fun ω => ext hb D.c (fk D ha ω)
  let g₀ : D.Ω → Fld (punct (bU D a)) := fun ω => distPullback hS (g ω)
  have hr := ext_ae hb D.c (measurable_fk D ha) (fk_char D ha)
  have hgm : Measurable[𝒢 ()] g := P801.FullRecord.gm (mΩ := D.mΩ) hF
  have hle : 𝒢 () ≤ D.mΩ := P801.FullRecord.le (mΩ := D.mΩ) hF
  obtain ⟨g', hfull, hlim, hres⟩ := exists_record (P := D.P) (U := bU D a) (G := univ)
    (h := h') (g := g₀) (O := O') (ns := P1183.sub hb D.c) hle hb MeasurableSet.univ
    (by rw [measure_univ]; exact one_ne_zero)
    ((measurable_ext hb D.c).comp (measurable_fk D ha)) ((measurable_distPullback hS).comp hgm) om
    hO' (sub_mono hb D.c)
    (ext_lim hb D.c (measurable_fk D ha) (fk_char D ha)) fun E hE _ χ => by
      have e1 : ∫ ω in E, cis (h' ω (up χ)) ∂D.P =
          ∫ ω in E, cis (D.h ω (confPushTest hS χ)) ∂D.P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hr] with ω hω
        have : h' ω (up χ) = D.h ω (confPushTest hS χ) := by
          refine (restrict_apply (h' ω) χ).symm.trans ?_
          exact congrArg (fun T : Fld (punct (bU D a)) => T χ) hω
        rw [this]
      rw [e1, P801.FullRecord.cond (mΩ := D.mΩ) hF E hE]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hA, P801.FullRecord.sub (mΩ := D.mΩ) hF] with ω h1 h2
      have := green_push D.valid ha h2 h1 (hO' ω) χ
      rw [← hSd] at this
      show charGaussian _ _ = charGaussian _ _
      rw [this]
      rfl
  exact ⟨g', ⟨P801.FullRecordOn.le (mΩ := D.mΩ) hfull, P801.FullRecordOn.hm (mΩ := D.mΩ) hfull,
    P801.FullRecordOn.gm (mΩ := D.mΩ) hfull, P801.FullRecordOn.om (mΩ := D.mΩ) hfull,
    ae_of_all _ hO', fun E hE => P801.FullRecordOn.cond (mΩ := D.mΩ) hfull E hE (subset_univ _)⟩,
    ⟨fun φ => (hlim φ).mono fun ω h => h trivial, hres.mono fun ω h => h trivial⟩⟩

variable {D ha} {P : Measure D.Ω} {g : D.Ω → Fld D.U} {g' : D.Ω → Fld (bU D a)}

/-- The harmonic mean in the bounded chart. -/
theorem Moved.mean (hM : Moved P D ha g g') {O O' : D.Ω → Window} (hO' : ∀ ω, O' ω ≤ bU D a)
    {v : D.Ω → ℂ → ℝ}
    (h : ∀ᵐ ω ∂P, (∀ w, w ≠ 0 → (w ∈ points (O' ω) ↔ bk a w ∈ points (O ω))) ∧
      Harmonic (points (O ω)) (v ω) ∧ (∃ M : ℝ, ∀ z ∈ points (O ω), |v ω z| ≤ M) ∧
      ∀ φ : Test D.U, tsupport φ ⊆ points (O ω) → g ω φ = ∫ z, v ω z * φ z) :
    ∀ᵐ ω ∂P, Harmonic (points (O' ω)) (vx a (v ω)) ∧
      ∀ φ : Test (bU D a), tsupport φ ⊆ points (O' ω) → g' ω φ = ∫ z, vx a (v ω) z * φ z := by
  have hall : ∀ᵐ ω ∂P, ∀ n j, Tendsto (fun k => g ω (confPushTest (bij D.valid ha)
      (cut (P1183.sub (bd D ha) D.c (asTest (bU D a) (comb (dsk n) j)) k)
        (asTest (bU D a) (comb (dsk n) j))))) atTop
      (𝓝 (g' ω (asTest (bU D a) (comb (dsk n) j)))) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun j => hM.lim _
  filter_upwards [h, hall, hM.eq] with ω ⟨hA, hv, ⟨M, hb⟩, hm⟩ hl he
  have hh := vx_harm hA hv hb
  refine ⟨hh, fun φ hs => ?_⟩
  exact mean_push (bij D.valid ha) hA (hO' ω) hm
    (fun w hw => (hh w hw).1.continuousAt.continuousWithinAt) he
    (fun φ => sub_mono (bd D ha) D.c φ) hl φ hs

/-- A bound of the full mean by a multiple of the mass, tests across the free part included. -/
theorem Moved.bound (hM : Moved P D ha g g') {c m : ℝ}
    (h : ∀ᵐ ω ∂P, ∀ φ : Test D.U, (∀ z, 0 ≤ φ z) → |g ω φ - c * ∫ z, φ z| ≤ m * ∫ z, φ z)
    (θ : Test (bU D a)) (hθ : ∀ z, 0 ≤ θ z) :
    ∀ᵐ ω ∂P, |g' ω θ - c * ∫ z, θ z| ≤ m * ∫ z, θ z := by
  filter_upwards [h, hM.lim θ] with ω h1 h2
  set ns := P1183.sub (bd D ha) D.c θ
  have h3 : Tendsto (fun n => ∫ z, cut (ns n) θ z) atTop (𝓝 (∫ z, θ z)) := by
    have := (lim_of_dom θ (g := fun _ => (1 : ℝ))
      ((continuous_const.continuousOn).integrableOn_compact θ.hasCompactSupport)).comp
        (sub_mono (bd D ha) D.c θ).tendsto_atTop
    simpa only [one_mul, Function.comp_def] using this
  refine le_of_tendsto_of_tendsto ((h2.sub (h3.const_mul c)).abs) (h3.const_mul m)
    (Eventually.of_forall fun n => ?_)
  have hpos : ∀ z, 0 ≤ confPushTest (bij D.valid ha) (cut (ns n) θ) z := fun z => by
    change 0 ≤ SmallGammaGeodesics.CC.confPullFun _ _ _ z
    by_cases hz : z ∈ (D.U : Set ℂ)
    · rw [SmallGammaGeodesics.CC.confPullFun_of_mem hz]
      refine mul_nonneg (sq_nonneg _) ?_
      rw [cut_apply]
      exact mul_nonneg (sub_nonneg.2 (bmp _).le_one) (hθ _)
    · rw [SmallGammaGeodesics.CC.confPullFun_of_notMem hz]
  have h4 := h1 _ hpos
  have e : ∫ z, confPushTest (bij D.valid ha) (cut (ns n) θ) z = ∫ z, cut (ns n) θ z := by
    have := integral_mul_confPushTest (bij D.valid ha) (cut (ns n) θ) (fun _ => 1)
    simpa only [one_mul] using this
  rw [e] at h4
  exact h4

end CriticalFK.P1211
