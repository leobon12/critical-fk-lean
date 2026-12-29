import CriticalFK.P11TwoChartScalar
import CriticalFK.P11SphereCharts
import MoT.S03S2F

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P11
open ST2

def background (q : ℝ) (z : ℂ) : ℝ := q / 2 * Real.log (ground z)

theorem background_continuous (q : ℝ) : Continuous (background q) :=
  continuous_const.mul (P10.ground_continuous.log (fun z => (P10.ground_pos z).ne'))

theorem background_inverse (γ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    background (MoT.Q γ) (1 / z) + MoT.corr γ (fun z => 1 / z) z =
      background (MoT.Q γ) z := by
  have hd := MoT.S04C1.conf_inv_plane.deriv_ne ((MoT.S03F3.mem_deleted z).2 hz)
  have h := congrArg Real.log (inversion_ground hz)
  rw [Real.log_mul (P10.ground_pos (1 / z)).ne'
    (pow_ne_zero _ (norm_ne_zero_iff.2 hd)), Real.log_pow] at h
  unfold background MoT.corr
  rw [← h]
  ring

theorem subtract_background_inverse {γ : ℝ} {h k : PlaneField}
    (he : MoT.chg γ deletedPlane (fun z => 1 / z)
      (restrictField deletedPlane h) = restrictField deletedPlane k) :
    MoT.S03F1.comp deletedPlane (fun z => 1 / z)
      (restrictField deletedPlane (h + regular ⊤ (fun z => -background (MoT.Q γ) z))) =
    restrictField deletedPlane (k + regular ⊤ (fun z => -background (MoT.Q γ) z)) := by
  let b := background (MoT.Q γ)
  have hb := background_continuous (MoT.Q γ)
  have hbL : LocallyIntegrableOn (fun z => -b z) (points (⊤ : Window)) :=
    hb.neg.locallyIntegrable.locallyIntegrableOn _
  have hc := MoT.S04C1.conf_inv_plane
  ext φ
  obtain ⟨ψ, hψ, _⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  have hh := congrArg (fun f : Fld deletedPlane => f φ) he
  change pullAdd deletedPlane (fun z => 1 / z) (MoT.corr γ (fun z => 1 / z))
    (restrictField deletedPlane h) φ = _ at hh
  rw [hψ.apply hc.diff hc.inj hc.maps (hc.corr_cont γ),
    Lib.N21_2Fin.restrict_eval le_top h ψ (planeTest ψ) rfl,
    Lib.N21_2Fin.restrict_eval le_top k φ (planeTest φ) rfl] at hh
  change pullAdd deletedPlane (fun z => 1 / z) (fun _ => 0)
    (restrictField deletedPlane (h + regular ⊤ (fun z => -b z))) φ = _
  rw [hψ.apply hc.diff hc.inj hc.maps continuousOn_const,
    show (∫ z : ℂ, (0 : ℝ) * φ z) = 0 by simp, add_zero,
    Lib.N21_2Fin.restrict_eval le_top _ ψ (planeTest ψ) rfl,
    Lib.N21_2Fin.restrict_eval le_top _ φ (planeTest φ) rfl]
  change h (planeTest ψ) + regular ⊤ (fun z => -b z) (planeTest ψ) =
    k (planeTest φ) + regular ⊤ (fun z => -b z) (planeTest φ)
  rw [Lib.N25_2.regular_apply hbL, Lib.N25_2.regular_apply hbL]
  have hi := hψ.integral hc.diff hc.inj hc.maps (fun z => -b z)
  change (∫ z, -b z * ψ z) = ∫ z, -b (1 / z) * φ z at hi
  change h (planeTest ψ) + (∫ z, -b z * ψ z) = k (planeTest φ) + ∫ z, -b z * φ z
  rw [hi]
  have hI : (∫ z, -b (1 / z) * φ z) =
      (∫ z, MoT.corr γ (fun z => 1 / z) z * φ z) + ∫ z, -b z * φ z := by
    have hb' : ContinuousOn (fun z => -b z) (points deletedPlane) := hb.neg.continuousOn
    rw [← integral_add (Lib.N4_6FieldCompose.integrable_mul_test (hc.corr_cont γ) φ)
      (Lib.N4_6FieldCompose.integrable_mul_test hb' φ)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    dsimp only
    by_cases hz : z ∈ points deletedPlane
    · have hi := background_inverse γ ((MoT.S03F3.mem_deleted z).1 hz)
      change b (1 / z) + _ = b z at hi
      rw [← hi]
      ring
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))]
      simp
  rw [hI, ← hh]
  ring

theorem sphere_round_regular (γ W A : ℝ) : ∀ᵐ h ∂MoT.sphereAt γ W A,
    ∃ H : HMinusOne, localField (MoT.Q γ) H = h := by
  filter_upwards [sphere_two_charts γ W A] with h hh
  obtain ⟨hh, k, hk, he⟩ := hh
  have hcont := (background_continuous (MoT.Q γ)).neg
  obtain ⟨H, hH⟩ := two_chart_scalar
    (MoT.S15O3.add_cont hcont.continuousOn (by norm_num) hh)
    (MoT.S15O3.add_cont hcont.continuousOn (by norm_num) hk)
    (subtract_background_inverse he)
  refine ⟨H, ?_⟩
  unfold localField
  rw [hH]
  change h + regular ⊤ (fun z => -background (MoT.Q γ) z) +
    regular ⊤ (background (MoT.Q γ)) = h
  rw [MoT.S03S2.reg_neg
    ((background_continuous (MoT.Q γ)).locallyIntegrable.locallyIntegrableOn _)]
  abel

end CriticalFK.P11
