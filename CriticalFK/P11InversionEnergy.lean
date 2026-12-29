import CriticalFK.P10Energy
import MoT.S04C1B

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P11
open ST2

def planeTest {V : Window} (φ : Test V) : PlaneTest :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

theorem inversion_ground {z : ℂ} (hz : z ≠ 0) :
    ground (1 / z) * ‖deriv (fun w : ℂ => 1 / w) z‖ ^ 2 = ground z := by
  have hd : deriv (fun w : ℂ => 1 / w) z = -(z ^ 2)⁻¹ := by
    simpa only [one_div] using (hasDerivAt_inv hz).deriv
  rw [hd, norm_neg, norm_inv, norm_pow]
  simp only [ground, one_div, norm_inv]
  field_simp [norm_ne_zero_iff.2 hz]
  ring

theorem inverse_round_norm {V : Window} (hV : V ≤ deletedPlane)
    (φ : Test V) (ψ : PlaneTest)
    (he : ∀ z ∈ points V, ψ (1 / z) = φ z)
    (hs : tsupport ψ ⊆ (fun z : ℂ => 1 / z) '' points V) :
    ‖hOneTest (planeTest φ)‖ = ‖hOneTest ψ‖ := by
  have hc : MoT.Conf (fun z : ℂ => 1 / z) V ⊤ :=
    ⟨MoT.S04C1.conf_inv_plane.diff.mono hV,
      MoT.S04C1.conf_inv_plane.inj.mono hV, fun _ _ => trivial⟩
  let a : Test V := ⟨fun z => φ z * ground z,
    φ.contDiff.mul P10.ground_smooth, φ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  let b := P10.mulTestCLM ground P10.ground_smooth ψ
  have hp : Lib.N21_2Fin.IsPush (fun z : ℂ => 1 / z) V a b := by
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · change ψ y * ground y = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), zero_mul]
    · change ψ (1 / z) * ground (1 / z) * _ = φ z * ground z
      rw [mul_assoc, inversion_ground ((MoT.S03F3.mem_deleted z).1 (hV hz)), he z hz]
  have hm := hp.integral hc.diff hc.inj hc.maps (fun z => ψ z)
  have hm' : (∫ z : ℂ, ground z * ψ z ^ 2) =
      ∫ z : ℂ, ground z * (planeTest φ z) ^ 2 := by
    convert hm using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun z => by change _ = ψ z * (ψ z * ground z); ring
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      change ground z * φ z ^ 2 = ψ (1 / z) * (φ z * ground z)
      by_cases hz : z ∈ points V
      · rw [he z hz]; ring
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))]
        ring
  let g : LQGMetric.MarkovZB.zsSub (V : Set ℂ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  let u : LQGMetric.MarkovZB.zsSub ((⊤ : Window) : Set ℂ) :=
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hpu : Lib.N40_4Fin.Pulled (fun z : ℂ => 1 / z) V g u :=
    ⟨fun z hz => (he z hz).symm, hs⟩
  have hg := hpu.energy hc.diff hc.inj
  have hg' : (∫ z : ℂ, ‖fderiv ℝ (fun w => planeTest φ w) z‖ ^ 2) =
      ∫ z : ℂ, ‖fderiv ℝ (fun w => ψ w) z‖ ^ 2 := by
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi)⁻¹ ≠ 0) hg
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [P10.hOneTest_norm_energy, P10.hOneTest_norm_energy, hm', hg']

end CriticalFK.P11
