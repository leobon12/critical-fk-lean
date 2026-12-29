import CriticalFK.P1085Defs
import CriticalFK.P206SleeveLocal
import IGBlueprint.Lib.N21_2FinModA
import IGBlueprint.Lib.N21_2AnchorRestrict

/-! A local real lift near a wall extends to a global real lift without
changing either angular trace. This also handles the side containing infinity. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1085
open S10 P203 P205

/-- The epsilon defining a transported sleeve eventually selects its stated
smooth density. Initial, possibly invalid, sleeves do not affect a trace. -/
theorem transportedSleeve_formula {f : SphereMap} {V : Region}
    (hf : Extended f disc V) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, ⇑(transportedSleeve ⊤ f θ n ψ) =
      fun z => if pt z ∈ f '' disc then
        sleeveDensity n ψ (cis (-θ) * coord f z) * ‖deriv (coord f) z‖ ^ 2 else 0 := by
  obtain ⟨ρ, -, hρ, hfin⟩ := exists_collar hf
  have hev : ∀ᶠ n in atTop, 2 * sleeveWidth n < 1 - ρ := by
    have ht := width_tendsto.const_mul 2
    rw [mul_zero] at ht
    exact ht.eventually_lt_const (sub_pos.mpr hρ)
  filter_upwards [hev] with n hn
  let W : Window := ⟨flat V, flat_open hf.1.2.1.1⟩
  have hd : DifferentiableOn ℂ (coord f) (points W) := coord_diff hf
  have hi : InjOn (coord f) (points W) := coord_inj hf
  let χ : ℂ → ℝ := fun w => sleeveDensity n ψ (cis (-θ) * w)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    (density_smooth n hψ).comp (contDiff_const.mul contDiff_id)
  have h0 : ∀ w ∉ sleeve n, χ w = 0 := fun w hw => density_off fun h => hw (by
    simpa only [sleeve, mem_ofPred_eq, norm_cis_mul] using h)
  have hS : sleeve n ⊆ coord f '' points W := by
    show _ ⊆ coord f '' flat V
    rw [coord_image hf]
    intro w hw
    have h1 : ‖w‖ < 1 := by linarith [hw.2, width_pos n]
    exact ⟨h1, hfin w (by linarith [hw.1]) h1⟩
  have hform : (fun z => if pt z ∈ f '' disc then
      sleeveDensity n ψ (cis (-θ) * coord f z) * ‖deriv (coord f) z‖ ^ 2 else 0) =
      Lib.N79_1Cmn.pull W (coord f) χ := by
    funext z
    rw [image_disc hf]
    unfold Lib.N79_1Cmn.pull
    by_cases hz : pt z ∈ V
    · rw [indicator_of_mem (show z ∈ points W from hz), ite_eq_left hz]
    · rw [indicator_of_notMem (show z ∉ points W from hz), ite_eq_right hz]
  obtain ⟨h1, h2, -⟩ := Lib.N79_1Cmn.pull_test hd hi hχ (sleeve_compact n) h0 hS
  rw [← hform] at h1 h2
  funext z
  exact Lib.N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun _ _ => mem_univ _) z

theorem transportedSleeve_restrict {f : SphereMap} {V : Region}
    (hf : Extended f disc V) (U : Window) (hVU : frontier V ⊆ onSphere U)
    (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, asTest ⊤ (transportedSleeve U f θ n ψ) =
      transportedSleeve ⊤ f θ n ψ := by
  filter_upwards [transportedSleeve_formula hf θ hψ,
    P206.transported_support_neighborhood hf U hVU θ hψ] with n hn hs
  let φ := transportedSleeve ⊤ f θ n ψ
  have hu : ⇑(transportedSleeve U f θ n ψ) = φ := by
    funext z
    have h1 := φ.contDiff
    have h2 := φ.hasCompactSupport
    change tsupport φ ⊆ points U at hs
    change ⇑φ = _ at hn
    rw [hn] at h1 h2 hs
    rw [hn]
    exact Lib.N4_7Inv.asTest_apply_of (V := U) _ h1 h2 hs z
  ext z
  rw [Lib.N4_7Inv.asTest_apply_of _
    (transportedSleeve U f θ n ψ).contDiff
    (transportedSleeve U f θ n ψ).hasCompactSupport (fun _ _ => mem_univ _)]
  exact congrFun hu z

theorem angularTrace_restrict_iff {f : SphereMap} {V : Region}
    (hf : Extended f disc V) (U : Window) (hVU : frontier V ⊆ onSphere U)
    (h : PlaneField) (c : ℝ) :
    AngularTrace (restrictField U h) f c ↔ AngularTrace h f c := by
  have he (θ : ℝ) (ψ : ℝ → ℝ) (hψ : AngularTest ψ) :
      (fun n => restrictField U h (transportedSleeve U f θ n ψ)) =ᶠ[atTop]
        fun n => h (transportedSleeve ⊤ f θ n ψ) := by
    filter_upwards [transportedSleeve_restrict hf U hVU θ hψ] with n hn
    rw [Lib.N2_3R.restrictField_apply le_top, hn]
  constructor
  · intro hh θ ψ hψ
    exact (hh θ ψ hψ).congr' (he θ ψ hψ)
  · intro hh θ ψ hψ
    exact (hh θ ψ hψ).congr' (he θ ψ hψ).symm

theorem localLiftAtWall_extend (n : ℕ) (J : AuxiliaryField) (W : S10.Wall)
    (hW : W.Valid) (hball : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    (hl : LocalLiftAtWall (fieldBall n) (localField (fieldBall n) J) W) :
    ∃ h, LiftAtWall J W h := by
  obtain ⟨k, hk, ht⟩ := hl
  have he : reduceField commonPeriod (restrictField (fieldBall n) J.rep) =
      reduceField commonPeriod k := hk.symm
  obtain ⟨a, ha⟩ := Lib.N21_2Fin.reduce_eq_iff.mp he
  let h : PlaneField := shift J.rep (a * commonPeriod)
  have hr : restrictField (fieldBall n) h = k := by
    dsimp only [h]
    rw [Lib.N21_2.restrict_shift le_top]
    exact ha.symm
  refine ⟨h, ?_, ?_⟩
  · change reduceField commonPeriod h = J
    calc
      reduceField commonPeriod h = reduceField commonPeriod J.rep :=
        (Quot.sound ⟨a, rfl⟩).symm
      _ = J := Lib.N21_2.reduce_rep commonPeriod_pos J
  · intro s
    obtain ⟨B, hB⟩ := side_twoSides hW s
    have hU : frontier (W.side s) ⊆ onSphere (fieldBall n) := by
      rw [hB.frontierA]
      change W.loop.trace ⊆ IGBlueprint.pt '' points (fieldBall n)
      rw [points_fieldBall]
      exact hball
    apply (angularTrace_restrict_iff (sideChart_spec hW s).1 _ hU h _).mp
    rw [hr]
    exact ht s

end CriticalFK.P1085
