import CriticalFK.P1222Green

/-! P1222: the part `X` in a stable window `D` of a noise `W` which is itself
the part in `A ⊇ D` of a zero-boundary field `Z` on `M`. `X φ` is independent of
all `W η`, `η` off `D`, and `W (φ - ψ)` is close to `X φ` if the variance is. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open LQGMetric LQGMetric.MarkovGauss LQGMetric.MarkovZB InteractingSLE.GFF
open scoped RealInnerProductSpace ENNReal
namespace CriticalFK.P1222
open P201 (gv adm)
open P801 (StableWindow)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M A D : Window}

/-- The square integrable classes of the pairings. -/
def lc {Y : Ω → Fld M} (h : ∀ φ : Test M, MemLp (fun ω => Y ω φ) 2 P) :
    Test M →ₗ[ℝ] Lp ℝ 2 P where
  toFun φ := (h φ).toLp _
  map_add' φ ψ := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => map_add (Y ω) φ ψ)
  map_smul' a φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => map_smul (Y ω) a φ)

theorem lc_ae {Y : Ω → Fld M} (h : ∀ φ : Test M, MemLp (fun ω => Y ω φ) 2 P) (φ : Test M) :
    lc h φ =ᵐ[P] fun ω => Y ω φ := (h φ).coeFn_toLp

theorem ext_mem {Y : Ω → Fld M} (h : IsZBGFFExtOn A M Y P) (φ : Test M) :
    MemLp (fun ω => Y ω φ) 2 P := (h.gaussian.hasGaussianLaw_eval φ).memLp_two

theorem zb_mem {Z : Ω → Fld M} (h : IsZeroBoundaryGFF M Z P) (φ : Test M) :
    MemLp (fun ω => Z ω φ) 2 P := (h.process.gaussian.hasGaussianLaw_eval φ).memLp_two

variable [IsProbabilityMeasure P]

theorem ext_sq {Y : Ω → Fld M} (h : IsZBGFFExtOn A M Y P) (φ : Test M) :
    ‖lc (ext_mem h) φ‖ ^ 2 = gv (A : Set ℂ) φ := by
  rw [← real_inner_self_eq_norm_sq]
  exact (inner_toLp_eq_cov (ext_mem h φ) (ext_mem h φ) (h.centered φ)).trans (h.covariance_eq' φ φ)

theorem zb_sq {Z : Ω → Fld M} (h : IsZeroBoundaryGFF M Z P) (φ : Test M) :
    ‖lc (zb_mem h) φ‖ ^ 2 = gv (M : Set ℂ) φ := by
  rw [← real_inner_self_eq_norm_sq]
  exact (inner_toLp_eq_cov (zb_mem h φ) (zb_mem h φ) (h.process.centered φ)).trans (h.process.covariance_eq φ φ)

/-- Pythagoras for one Markov decomposition. -/
theorem harm_sq {Z Y : Ω → Fld M} (hZ : IsZeroBoundaryGFF M Z P)
    (h : IsMarkovDecomposition A M Z Y P) (φ : Test M) :
    ‖lc (zb_mem hZ) φ - lc (ext_mem h.isZBGFFExtOn) φ‖ ^ 2 =
      gv (M : Set ℂ) φ - gv (A : Set ℂ) φ := by
  set z := lc (zb_mem hZ) φ
  set y := lc (ext_mem h.isZBGFFExtOn) φ
  have hi : ⟪z - y, y⟫ = 0 := by
    have hind : IndepFun (fun ω => (Z ω - Y ω) φ) (fun ω => Y ω φ) P :=
      h.indepFun.symm.comp (measurable_distOn_apply φ) (measurable_distOn_apply φ)
    have hm := h.isZBGFFExtOn.measurable
    rw [L2.inner_def]
    have he : (fun ω => ⟪(z - y : Lp ℝ 2 P) ω, y ω⟫) =ᵐ[P]
        (fun ω => (Z ω - Y ω) φ) * fun ω => Y ω φ := by
      filter_upwards [Lp.coeFn_sub z y, lc_ae (zb_mem hZ) φ, lc_ae (ext_mem h.isZBGFFExtOn) φ]
        with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, mul_comm]
      rfl
    rw [integral_congr_ae he, hind.integral_mul_eq_mul_integral
      (((measurable_distOn_apply φ).comp hZ.measurable).sub
        ((measurable_distOn_apply φ).comp hm)).aestronglyMeasurable
      ((measurable_distOn_apply φ).comp hm).aestronglyMeasurable,
      h.isZBGFFExtOn.centered φ, mul_zero]
  have h1 : ‖z‖ ^ 2 = ‖z - y‖ ^ 2 + ‖y‖ ^ 2 := by
    have := norm_add_sq_real (z - y) y
    rw [sub_add_cancel, hi] at this
    linarith
  rw [← zb_sq hZ φ, ← ext_sq h.isZBGFFExtOn φ]
  linarith

theorem ext_off {X : Ω → Fld M} (h : IsZBGFFExtOn D M X P) {ψ : Test M} (hψ : Off D ψ) :
    lc (ext_mem h) ψ = 0 := by
  have := ext_sq h ψ
  rw [gv_off_zero hψ] at this
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem norm_zero_of_sq {E : Type*} [NormedAddCommGroup E] {u : ℕ → E}
    (h : Tendsto (fun k => ‖u k‖ ^ 2) atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := (Real.continuous_sqrt.tendsto _).comp h
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun n => Real.sqrt_sq (norm_nonneg _)

section
variable {Z W X : Ω → Fld M} (hM : Bornology.IsBounded (points M)) (hne : (points M).Nonempty)
  (hZ : IsZeroBoundaryGFF M Z P) (hW : IsMarkovDecomposition A M Z W P)
  (hX : IsMarkovDecomposition D M Z X P) (hDA : D ≤ A) (hAM : A ≤ M)
  (hs : StableWindow D) (hD : closure (points D) ⊆ points M)
include hM hne hZ hW hX hDA hAM hs hD

theorem noise_lim (φ : Test M) : ∃ ψ : ℕ → Test M, (∀ k, Off D (ψ k)) ∧
    Tendsto (fun k => lc (ext_mem hW.isZBGFFExtOn) (φ - ψ k)) atTop
      (𝓝 (lc (ext_mem hX.isZBGFFExtOn) φ)) := by
  obtain ⟨ψ, h1, h2⟩ := near_seq hM hne hs hD φ
  refine ⟨ψ, h1, ?_⟩
  have h0 : Tendsto (fun k => gv (M : Set ℂ) (φ - ψ k) - gv (D : Set ℂ) φ) atTop (𝓝 0) := by
    simpa using h2.sub_const (gv (D : Set ℂ) φ)
  have a1 : Tendsto (fun k => lc (zb_mem hZ) (φ - ψ k) -
      lc (ext_mem hW.isZBGFFExtOn) (φ - ψ k)) atTop (𝓝 0) := by
    refine norm_zero_of_sq (squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) h0)
    rw [harm_sq hZ hW]
    linarith [gv_low hM hDA hAM φ (h1 k)]
  have a2 : Tendsto (fun k => lc (zb_mem hZ) (φ - ψ k) -
      lc (ext_mem hX.isZBGFFExtOn) (φ - ψ k)) atTop (𝓝 0) := by
    refine norm_zero_of_sq (h0.congr fun k => ?_)
    rw [harm_sq hZ hX, gv_off φ (h1 k)]
  have a3 := (a2.sub a1).add_const (lc (ext_mem hX.isZBGFFExtOn) φ)
  rw [sub_zero, zero_add] at a3
  refine a3.congr fun k => ?_
  have : lc (ext_mem hX.isZBGFFExtOn) (φ - ψ k) = lc (ext_mem hX.isZBGFFExtOn) φ := by
    rw [map_sub, ext_off hX.isZBGFFExtOn (h1 k), sub_zero]
  rw [this]
  abel

theorem noise_orth (φ : Test M) {η : Test M} (hη : Off D η) :
    ⟪lc (ext_mem hX.isZBGFFExtOn) φ, lc (ext_mem hW.isZBGFFExtOn) η⟫ = 0 := by
  obtain ⟨ψ, h1, h2⟩ := noise_lim hM hne hZ hW hX hDA hAM hs hD φ
  set x := lc (ext_mem hX.isZBGFFExtOn) φ
  set y := lc (ext_mem hW.isZBGFFExtOn) η with hy
  have key : ∀ t : ℝ, ‖x‖ ^ 2 ≤ ‖x - t • y‖ ^ 2 := by
    intro t
    refine ge_of_tendsto (((h2.sub_const (t • y)).norm).pow 2) (Eventually.of_forall fun k => ?_)
    have ho : Off D (ψ k + t • η) :=
      mem_offS.1 ((offS M D).add_mem (mem_offS.2 (h1 k)) ((offS M D).smul_mem t (mem_offS.2 hη)))
    have he : lc (ext_mem hW.isZBGFFExtOn) (φ - ψ k) - t • y =
        lc (ext_mem hW.isZBGFFExtOn) (φ - (ψ k + t • η)) := by
      rw [hy, ← map_smul, ← map_sub, sub_sub]
    rw [he, ext_sq hW.isZBGFFExtOn, ext_sq hX.isZBGFFExtOn]
    exact gv_low hM hDA hAM φ ho
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖y‖ ^ 2 - 2 * t * ⟪x, y⟫ := by
    intro t
    have := key t
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at this
    linarith
  by_contra h0
  have h3 := hq (⟪x, y⟫ / (‖y‖ ^ 2 + 1))
  have hp : 0 < ‖y‖ ^ 2 + 1 := by positivity
  have hx : 0 < ⟪x, y⟫ ^ 2 := by positivity
  have e : (⟪x, y⟫ / (‖y‖ ^ 2 + 1)) ^ 2 * ‖y‖ ^ 2 - 2 * (⟪x, y⟫ / (‖y‖ ^ 2 + 1)) * ⟪x, y⟫ =
      -(⟪x, y⟫ ^ 2 * (‖y‖ ^ 2 + 2)) / (‖y‖ ^ 2 + 1) ^ 2 := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), zero_mul] at h3
  nlinarith [mul_pos hx (show 0 < ‖y‖ ^ 2 + 2 by positivity)]

theorem noise_resid (φ : Test M) {ψ : Test M} (hψ : Off D ψ) :
    ‖lc (ext_mem hW.isZBGFFExtOn) (φ - ψ) - lc (ext_mem hX.isZBGFFExtOn) φ‖ ^ 2 =
      gv (A : Set ℂ) (φ - ψ) - gv (D : Set ℂ) φ := by
  obtain ⟨ψ', h1, h2⟩ := noise_lim hM hne hZ hW hX hDA hAM hs hD φ
  have ho := fun {η : Test M} (h : Off D η) => noise_orth hM hne hZ hW hX hDA hAM hs hD φ h
  set x := lc (ext_mem hX.isZBGFFExtOn) φ with hx
  set w := lc (ext_mem hW.isZBGFFExtOn)
  have e1 : ∀ k, ⟪x, w (φ - ψ' k)⟫ = ⟪x, w φ⟫ := fun k => by
    rw [map_sub, inner_sub_right, ho (h1 k), sub_zero]
  have e2 : ⟪x, w φ⟫ = ‖x‖ ^ 2 := by
    have := (tendsto_const_nhds (x := x)).inner h2 (𝕜 := ℝ)
    simp only [e1] at this
    rw [← real_inner_self_eq_norm_sq]
    exact tendsto_nhds_unique tendsto_const_nhds this
  have e3 : ⟪w (φ - ψ), x⟫ = ‖x‖ ^ 2 := by
    rw [real_inner_comm, map_sub, inner_sub_right, ho hψ, sub_zero, e2]
  rw [norm_sub_sq_real, e3, ext_sq hW.isZBGFFExtOn, hx, ext_sq hX.isZBGFFExtOn]
  ring

theorem noise_indep (φ : Test M) :
    IndepFun (fun ω => X ω φ) (fun ω (η : {η : Test M // Off D η}) => W ω η.1) P := by
  obtain ⟨ψ, h1, h2⟩ := noise_lim hM hne hZ hW hX hDA hAM hs hD φ
  have hg := hW.isZBGFFExtOn.gaussian
  have hmem : lc (ext_mem hX.isZBGFFExtOn) φ ∈
      gaussSpace (fun (φ : Test M) ω => W ω φ) (ext_mem hW.isZBGFFExtOn) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h2
      (Eventually.of_forall fun k => toLp_mem_gaussSpace (ext_mem hW.isZBGFFExtOn) _)
  have hi := indepFun_of_inner_eq_zero hg hW.isZBGFFExtOn.centered (ext_mem hW.isZBGFFExtOn)
    (fun _ : Unit => lc (ext_mem hX.isZBGFFExtOn) φ) (fun _ => hmem)
    (fun η : {η : Test M // Off D η} => η.1)
    (fun _ η => noise_orth hM hne hZ hW hX hDA hAM hs hD φ η.2)
  exact (hi.comp (measurable_pi_apply ()) measurable_id).congr
    (lc_ae (ext_mem hX.isZBGFFExtOn) φ) EventuallyEq.rfl

end
end CriticalFK.P1222
