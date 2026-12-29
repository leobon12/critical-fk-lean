import CriticalFK.P205Bump
import IGBlueprint.Lib.N79_1CmnTst
import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N74_1Circle

/-! P205: a disk chart of a region of the sphere, which may contain the pole, and the
transported sleeve tests of S10 written out. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint CriticalFK.S10
open IGBlueprint.Lib.HydroBdry (T T_pt T_image_half holoAt_T mem_H_ne extended_comp isRegion_half')
open IGBlueprint.Lib.N74_1Full (pt_value continuousAt_value' mem_disc)
open scoped ContDiff Classical
namespace CriticalFK.P205

variable {f : SphereMap} {V : Region}

/-- The plane points of a region of the sphere. -/
def flat (V : Region) : Set ℂ := {z | pt z ∈ V}

theorem flat_open (hV : IsOpen V) : IsOpen (flat V) := hV.preimage OnePoint.continuous_coe

/-- Boundary points of the disk do not go into the region. -/
theorem disc_out (hf : Extended f disc V) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : f (pt ζ) ∉ V := by
  have hg : Extended (f ∘ T) half V := extended_comp hf T_image_half isRegion_half' fun z hz => by
    have hz' : z ∈ H := Lib.N6_6.mem_of_pt_mem_half hz
    exact ⟨_, T_pt (mem_H_ne hz'), holoAt_T (mem_H_ne hz')⟩
  have h1 : T.symm (pt ζ) ∈ closure half := by
    have h2 : T '' closure half = closure disc := by rw [T.image_closure, T_image_half]
    have h3 : pt ζ ∈ closure disc := image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨ζ, by rw [Lib.N74_1Full.closure_D]; exact mem_closedBall_zero_iff.2 hζ.le, rfl⟩
    rw [← h2] at h3
    obtain ⟨x, hx, hx'⟩ := h3
    rwa [← hx', T.symm_apply_apply]
  have h4 : T.symm (pt ζ) ∉ half := fun h => by
    have h5 : pt ζ ∈ disc := by
      rw [← T_image_half]; exact ⟨_, h, T.apply_symm_apply _⟩
    obtain ⟨w, hw, hw'⟩ := h5
    have : w = ζ := OnePoint.coe_injective hw'
    have h6 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    rw [this, hζ] at h6
    exact lt_irrefl _ h6
  have := Lib.N77_3Fin.Sup.ext_out hg h1 h4
  rwa [Function.comp_apply, T.apply_symm_apply] at this

theorem disc_in (hf : Extended f disc V) {z : ℂ} (hz : ‖z‖ < 1) : f (pt z) ∈ V :=
  hf.1.2.2.1.mapsTo (mem_disc (mem_ball_zero_iff.2 hz))

theorem image_disc (hf : Extended f disc V) : f '' disc = V := hf.1.2.2.1.image_eq

theorem chart_cont (hf : Extended f disc V) : ContinuousOn (fun z => f (pt z)) (closedBall 0 1) :=
  hf.2.comp OnePoint.continuous_coe.continuousOn fun z hz =>
    image_closure_subset_closure_image OnePoint.continuous_coe
      ⟨z, by rwa [Lib.N74_1Full.closure_D], rfl⟩

/-- The disk coordinate of a point of the region. -/
abbrev coord (f : SphereMap) : ℂ → ℂ := localCoord (InverseOn f disc)

theorem coord_spec (hf : Extended f disc V) {z : ℂ} (hz : pt z ∈ V) :
    ‖coord f z‖ < 1 ∧ f (pt (coord f z)) = pt z := by
  obtain ⟨x, hx, hx'⟩ := hf.1.2.2.1.surjOn hz
  have h1 := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ f x = pt z) ⟨x, hx, hx'⟩
  obtain ⟨⟨w, hw, hw'⟩, h2⟩ := h1
  have h3 : InverseOn f disc (pt z) = pt w := hw'.symm
  have h4 : coord f z = w := by show value (InverseOn f disc (pt z)) = w; rw [h3]; rfl
  rw [h4]
  refine ⟨mem_ball_zero_iff.1 hw, ?_⟩
  rw [← h2, hw']

theorem coord_eq (hf : Extended f disc V) {z w : ℂ} (hw : ‖w‖ < 1) (h : f (pt w) = pt z) :
    coord f z = w := by
  have hz : pt z ∈ V := h ▸ disc_in hf hw
  have h1 := coord_spec hf hz
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_disc (mem_ball_zero_iff.2 h1.1))
    (mem_disc (mem_ball_zero_iff.2 hw)) (h1.2.trans h.symm))

/-- The points of the disk which do not go to the pole. -/
def finDisc (f : SphereMap) : Set ℂ := {w | ‖w‖ < 1 ∧ f (pt w) ≠ pole}

theorem finDisc_open (hf : Extended f disc V) : IsOpen (finDisc f) := by
  have h1 : ContinuousOn (fun z => f (pt z)) (ball 0 1) := (chart_cont hf).mono ball_subset_closedBall
  have h2 := h1.isOpen_inter_preimage isOpen_ball (isClosed_singleton (x := pole)).isOpen_compl
  convert h2 using 1
  ext w
  simp [finDisc]

theorem pt_local {w : ℂ} (h : f (pt w) ≠ pole) : pt (localCoord f w) = f (pt w) := pt_value h

theorem local_mem (hf : Extended f disc V) {w : ℂ} (hw : w ∈ finDisc f) :
    localCoord f w ∈ flat V := by
  show pt (localCoord f w) ∈ V
  rw [pt_local hw.2]; exact disc_in hf hw.1

theorem coord_local (hf : Extended f disc V) {w : ℂ} (hw : w ∈ finDisc f) :
    coord f (localCoord f w) = w := coord_eq hf hw.1 (pt_local hw.2).symm

theorem local_coord (hf : Extended f disc V) {z : ℂ} (hz : z ∈ flat V) :
    localCoord f (coord f z) = z := by
  show value (f (pt (coord f z))) = z
  rw [(coord_spec hf hz).2]; rfl

theorem coord_mem (hf : Extended f disc V) {z : ℂ} (hz : z ∈ flat V) : coord f z ∈ finDisc f :=
  ⟨(coord_spec hf hz).1, by rw [(coord_spec hf hz).2]; exact OnePoint.coe_ne_infty _⟩

theorem local_diff (hf : Extended f disc V) : DifferentiableOn ℂ (localCoord f) (finDisc f) :=
  fun w hw => (hf.1.2.2.2.2 w (mem_disc (mem_ball_zero_iff.2 hw.1)) hw.2).differentiableWithinAt

theorem local_inj (hf : Extended f disc V) : InjOn (localCoord f) (finDisc f) := fun w hw w' hw' h => by
  rw [← coord_local hf hw, ← coord_local hf hw', h]

theorem local_image (hf : Extended f disc V) : localCoord f '' finDisc f = flat V := by
  refine Subset.antisymm ?_ fun z hz => ⟨coord f z, coord_mem hf hz, local_coord hf hz⟩
  rintro _ ⟨w, hw, rfl⟩
  exact local_mem hf hw

theorem coord_diff (hf : Extended f disc V) : DifferentiableOn ℂ (coord f) (flat V) := by
  rw [← local_image hf]
  exact SmallGammaGeodesics.CC.differentiableOn_leftInv (finDisc_open hf) (local_diff hf)
    (local_inj hf) fun w hw => coord_local hf hw

theorem coord_inj (hf : Extended f disc V) : InjOn (coord f) (flat V) := fun z hz z' hz' h => by
  rw [← local_coord hf hz, ← local_coord hf hz', h]

theorem coord_image (hf : Extended f disc V) : coord f '' flat V = finDisc f := by
  refine Subset.antisymm ?_ fun w hw => ⟨localCoord f w, local_mem hf hw, coord_local hf hw⟩
  rintro _ ⟨z, hz, rfl⟩
  exact coord_mem hf hz

/-- Near the circle the chart is finite. -/
theorem exists_collar (hf : Extended f disc V) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ w : ℂ, ρ < ‖w‖ → ‖w‖ < 1 → f (pt w) ≠ pole := by
  by_cases h : pole ∈ V
  · obtain ⟨x, hx, hx'⟩ := hf.1.2.2.1.surjOn h
    obtain ⟨w₀, hw₀, rfl⟩ := hx
    refine ⟨‖w₀‖, norm_nonneg _, mem_ball_zero_iff.1 hw₀, fun w h1 h2 h3 => ?_⟩
    have : w = w₀ := OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_disc (mem_ball_zero_iff.2 h2))
      (mem_disc hw₀) (h3.trans hx'.symm))
    rw [this] at h1
    exact lt_irrefl _ h1
  · exact ⟨0, le_rfl, one_pos, fun w _ h2 h3 => h (h3 ▸ disc_in hf h2)⟩

theorem cis_neg_mul (θ : ℝ) (w : ℂ) : cis (-θ) * (cis θ * w) = w := by
  rw [← mul_assoc]
  unfold cis
  rw [← Complex.exp_add]
  simp

theorem norm_cis_mul (θ : ℝ) (w : ℂ) : ‖cis θ * w‖ = ‖w‖ := by
  rw [norm_mul, cis, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Rotations preserve the area. -/
theorem integral_turn (θ : ℝ) (g : ℂ → ℝ) : ∫ w, g (cis θ * w) = ∫ w, g w := by
  let R := rotation (⟨cis θ, by simp [Submonoid.unitSphere, cis, Complex.norm_exp_ofReal_mul_I]⟩ : Circle)
  exact R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding g

/-- **The transported sleeve written out**: from some index on it is an actual test, and its
integrals are sleeve integrals in the disk. -/
theorem transported (hf : Extended f disc V) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, tsupport (transportedSleeve ⊤ f θ n ψ) ⊆ flat V ∧
      ∀ u : ℂ → ℝ, ∫ z, u z * transportedSleeve ⊤ f θ n ψ z =
        ∫ w, sleeveDensity n ψ w * u (localCoord f (cis θ * w)) := by
  obtain ⟨ρ, -, hρ, hfin⟩ := exists_collar hf
  have hev : ∀ᶠ n in atTop, 2 * sleeveWidth n < 1 - ρ := by
    have := width_tendsto.const_mul 2
    rw [mul_zero] at this
    exact this.eventually_lt_const (by linarith)
  filter_upwards [hev] with n hn
  let W : Window := ⟨flat V, flat_open hf.1.2.1.1⟩
  have hd : DifferentiableOn ℂ (coord f) (points W) := coord_diff hf
  have hi : InjOn (coord f) (points W) := coord_inj hf
  set χ : ℂ → ℝ := fun w => sleeveDensity n ψ (cis (-θ) * w) with hχ
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := (density_smooth n hψ).comp (contDiff_const.mul contDiff_id)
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
  obtain ⟨h1, h2, h3⟩ := Lib.N79_1Cmn.pull_test hd hi hχs (sleeve_compact n) h0 hS
  have h4 : ∀ z, transportedSleeve ⊤ f θ n ψ z = Lib.N79_1Cmn.pull W (coord f) χ z := by
    intro z
    rw [← hform] at h1 h2 ⊢
    exact Lib.N4_7Inv.asTest_apply_of (V := ⊤) _ h1 h2 (fun x _ => mem_univ x) z
  have h5 : tsupport (transportedSleeve ⊤ f θ n ψ) ⊆ flat V := by
    rw [show ⇑(transportedSleeve ⊤ f θ n ψ) = Lib.N79_1Cmn.pull W (coord f) χ from funext h4]
    exact h3.trans (Lib.N79_1Cmn.back_sub hS)
  refine ⟨h5, fun u => ?_⟩
  simp only [h4]
  rw [Lib.N79_1Cmn.integral_pull hd hi u χ fun w hw => h0 w fun h => hw (hS h),
    ← integral_turn θ]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hχ, cis_neg_mul]
  by_cases hw : w ∈ sleeve n
  · have h6 : cis θ * w ∈ sleeve n := by
      simpa only [sleeve, mem_ofPred_eq, norm_cis_mul] using hw
    obtain ⟨z, hz, hz'⟩ := hS h6
    rw [← hz', Lib.N79_1Cmn.back_chart hi hz, local_coord hf hz, mul_comm]
  · rw [density_off hw, zero_mul, mul_zero]

end CriticalFK.P205
