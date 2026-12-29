import CriticalFK.P63Campbell

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63
open MoT MoT.Anc MoT.Pf.S24_N7 MoT.S06O2

def ins (γ : ℝ) (x z : ℂ) : ℝ := γ * bulkKer gp z x

theorem locInt_ins (γ : ℝ) (x : ℂ) : LocallyIntegrable (ins γ x) := by
  have h := (MoT.S03A12.loc_bulk cont_gp (z := x) (mem_univ x)).smul γ
  exact (locallyIntegrableOn_univ).1 h

theorem ins_formula (γ : ℝ) (x z : ℂ) :
    ins γ x z = γ * (-Real.log ‖z - x‖ + Real.posLog ‖z‖ + Real.posLog ‖x‖) := by
  unfold ins bulkKer gp
  ring

theorem corr_mul (γ : ℝ) (x z : ℂ) : corr γ (mulChart x) z = Q γ * Real.log ‖x‖ := by
  have h : deriv (mulChart x) z = x := by change deriv (fun z : ℂ => x * z) z = x; simp
  unfold corr
  rw [h]

theorem chg_reg {x : ℂ} (hx : x ≠ 0) (γ : ℝ) (Y : PlaneField) {f g : ℂ → ℝ}
    (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (he : ∀ᵐ z : ℂ, f (x * z) + Q γ * Real.log ‖x‖ = g z) :
    chg γ ⊤ (mulChart x) (Y + regular ⊤ f) =
      MoT.S03F1.comp ⊤ (mulChart x) Y + regular ⊤ g := by
  have hc := conf_mul_plane hx
  refine MoT.S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, hev⟩ := MoT.S03F3.push_eval hc φ
  unfold chg
  rw [hψ.apply hc.diff hc.inj hc.maps (hc.corr_cont γ), MoT.S03S2.add_app,
    MoT.S03S2.reg_apply (hf.locallyIntegrableOn _),
    MoT.S03S2.add_app, MoT.S03S2.reg_apply (hg.locallyIntegrableOn _), hev Y,
    hψ.integral hc.diff hc.inj hc.maps f, add_assoc]
  congr 1
  have hi := MoT.S03S2.int_test (hg.locallyIntegrableOn _) φ
  have hi2 := MoT.S03S2.int_test (MoT.S03S2.loc_cont (hc.corr_cont γ)) φ
  have e : (∫ z, f (mulChart x z) * φ z) =
      ∫ z, g z * φ z - corr γ (mulChart x) z * φ z := by
    refine integral_congr_ae (he.mono fun z hz => ?_)
    change f (x * z) * φ z = g z * φ z - corr γ (mulChart x) z * φ z
    rw [corr_mul]
    rw [← hz]
    ring
  rw [e, integral_sub hi hi2]
  ring

theorem ins_mul (γ : ℝ) {x z : ℂ} (hx : x ≠ 0) (hv : 0 ≤ Real.log ‖x‖)
    (hz : z ≠ 0) (hz1 : z ≠ 1) :
    ins γ x (x * z) = ins γ 1 z +
      γ / 2 * (|Real.log ‖z‖ + Real.log ‖x‖| + Real.log ‖x‖ - |Real.log ‖z‖|) := by
  have hx0 := norm_pos_iff.2 hx
  have hz0 := norm_pos_iff.2 hz
  have hxz0 := mul_pos hx0 hz0
  have hzz : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz1)
  have hp1 := posLog_identity hxz0
  have hp2 := posLog_identity hz0
  have hp3 := posLog_identity hx0
  rw [Real.log_mul hx0.ne' hz0.ne', add_comm (Real.log ‖x‖)] at hp1
  rw [abs_of_nonneg hv] at hp3
  rw [ins_formula, ins_formula, show x * z - x = x * (z - 1) by ring,
    norm_mul, norm_mul, Real.log_mul hx0.ne' hzz, norm_one, Real.posLog_one]
  linear_combination γ / 2 * hp1 - γ / 2 * hp2 + γ / 2 * hp3

/-- Multiplication by any nonzero complex number preserves the lateral field law. -/
def latMul (x : ℂ) (Y : PlaneField) : PlaneField := MoT.S03F1.comp ⊤ (mulChart x) Y

theorem mp_latMul {x : ℂ} (hx : x ≠ 0) : MeasurePreserving (latMul x) Lt Lt :=
  ⟨MoT.S03F1.measurable_comp (conf_mul_plane hx), (MoT.S03F3.symm_plane.1 x hx).2⟩

theorem good_tw {X : C(ℝ, ℝ)} (hX : GoodPath X) (b v : ℝ) :
    GoodPath (MoT.S24N8A.tw b v X) :=
  good_add hX (good_mean_path b (b * v))

end CriticalFK.P63
