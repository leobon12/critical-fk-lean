import CriticalFK.P11InversionEnergy
import CriticalFK.P11LocalRoundBound

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P11
open ST2

theorem inverse_test (φ : PlaneTest) (hφ : tsupport φ ⊆ {z | 1 ≤ ‖z‖}) :
    ∃ ψ : PlaneTest, tsupport ψ ⊆ points deletedPlane ∧
      tsupport ψ ⊆ Metric.closedBall 0 1 ∧
      (∀ z ≠ 0, ψ (1 / z) = φ z) ∧ ‖hOneTest ψ‖ = ‖hOneTest φ‖ := by
  have hφ' : tsupport φ ⊆ points deletedPlane := by
    intro z hz
    apply (MoT.S03F3.mem_deleted z).2
    intro hz0
    have : (1 : ℝ) ≤ ‖z‖ := hφ hz
    norm_num [hz0] at this
  let t : Test deletedPlane := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ'⟩
  let g : LQGMetric.MarkovZB.zsSub (deletedPlane : Set ℂ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ'⟩
  obtain ⟨u, hu, hs⟩ := Lib.N40_4Fin.push_fun
    MoT.S04C1.conf_inv_plane.diff MoT.S04C1.conf_inv_plane.inj g
  let ψ : PlaneTest := ⟨u.1, u.2.1, u.2.2.1, subset_univ _⟩
  have hψ : tsupport ψ ⊆ points deletedPlane :=
    hs.trans (image_subset_iff.2 MoT.S04C1.conf_inv_plane.maps)
  refine ⟨ψ, hψ, ?_, fun z hz => hu z ((MoT.S03F3.mem_deleted z).2 hz), ?_⟩
  · apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    by_contra hn
    have hn' : 1 < ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    have he := hu (1 / z) ((MoT.S03F3.mem_deleted _).2 (one_div_ne_zero hz0))
    simp only [one_div, inv_inv] at he
    apply hz
    change u.1 z = 0
    rw [he]
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hh := hφ h
    simp only [mem_ofPred_eq, norm_inv] at hh
    have : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn'
    exact (not_lt_of_ge hh) this
  · exact (inverse_round_norm le_rfl t ψ hu hs).symm

theorem inverse_pairing {h k : PlaneField}
    (he : MoT.S03F1.comp deletedPlane (fun z => 1 / z)
      (restrictField deletedPlane h) = restrictField deletedPlane k)
    (φ ψ : PlaneTest) (hφ : tsupport φ ⊆ points deletedPlane)
    (hψ : tsupport ψ ⊆ points deletedPlane)
    (hv : ∀ z ≠ 0, ψ (1 / z) = φ z) :
    h (groundTest φ) = k (groundTest ψ) := by
  let a : Test deletedPlane := ⟨groundTest φ, (groundTest φ).contDiff,
    (groundTest φ).hasCompactSupport, tsupport_mul_subset_left.trans hφ⟩
  let b : Test deletedPlane := ⟨groundTest ψ, (groundTest ψ).contDiff,
    (groundTest ψ).hasCompactSupport, tsupport_mul_subset_left.trans hψ⟩
  have hp : Lib.N21_2Fin.IsPush (fun z : ℂ => 1 / z) deletedPlane b a := by
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · have hy0 : y = 0 := by
        by_contra hn
        exact hy ⟨1 / y, (MoT.S03F3.mem_deleted _).2 (one_div_ne_zero hn), by simp⟩
      subst y
      change φ 0 * ground 0 = 0
      rw [image_eq_zero_of_notMem_tsupport (fun h => (MoT.S03F3.mem_deleted 0).1 (hφ h) rfl), zero_mul]
    · have hz0 := (MoT.S03F3.mem_deleted z).1 hz
      have he' := hv (1 / z) (one_div_ne_zero hz0)
      simp only [one_div, inv_inv] at he'
      change φ (1 / z) * ground (1 / z) * _ = ψ z * ground z
      rw [mul_assoc, inversion_ground hz0, one_div, ← he']
  have hh := congrArg (fun f : Fld deletedPlane => f b) he
  change pullAdd deletedPlane (fun z => 1 / z) (fun _ => 0)
    (restrictField deletedPlane h) b = _ at hh
  rw [hp.apply MoT.S04C1.conf_inv_plane.diff MoT.S04C1.conf_inv_plane.inj
    MoT.S04C1.conf_inv_plane.maps continuousOn_const,
    show (∫ z : ℂ, (0 : ℝ) * b z) = 0 by simp, add_zero,
    Lib.N21_2Fin.restrict_eval le_top h a (groundTest φ) rfl,
    Lib.N21_2Fin.restrict_eval le_top k b (groundTest ψ) rfl] at hh
  exact hh

theorem cutoff_complement_support (χ : ContDiffBump (0 : ℂ)) (hχ : 2 ≤ χ.rIn)
    (φ : PlaneTest) :
    tsupport (φ - P10.mulTestCLM χ χ.contDiff φ) ⊆ {z | 1 ≤ ‖z‖} := by
  apply closure_minimal _ (isClosed_le continuous_const continuous_norm)
  intro z hz
  by_contra hn
  have hz' : ‖z‖ < 1 := lt_of_not_ge hn
  have he : χ z = 1 := χ.one_of_mem_closedBall (by
    change dist z 0 ≤ χ.rIn
    rw [dist_zero_right]
    linarith)
  apply hz
  change φ z - φ z * χ z = 0
  rw [he]
  ring

theorem test_sub_norm (φ ψ : PlaneTest) :
    ‖hOneTest (φ - ψ)‖ ≤ ‖hOneTest φ‖ + ‖hOneTest ψ‖ := by
  simp only [← P10.hOneTestCLM_apply, map_sub]
  exact norm_sub_le _ _

theorem pair_ground_split (h : PlaneField) (φ ψ : PlaneTest) :
    h (groundTest φ) = h (groundTest ψ) + h (groundTest (φ - ψ)) := by
  rw [map_sub, map_sub]
  abel

theorem test_complement_norm (φ ψ : PlaneTest) (B : ℝ)
    (hB : ‖hOneTest ψ‖ ≤ B * ‖hOneTest φ‖) :
    ‖hOneTest (φ - ψ)‖ ≤ (1 + B) * ‖hOneTest φ‖ := by
  have hh := test_sub_norm φ ψ
  calc
    _ ≤ ‖hOneTest φ‖ + ‖hOneTest ψ‖ := hh
    _ ≤ ‖hOneTest φ‖ + B * ‖hOneTest φ‖ :=
      add_le_add (le_refl ‖hOneTest φ‖) hB
    _ = _ := by ring

theorem two_chart_scalar {h k : PlaneField}
    (hh : NegSobolev (1 / 8) h) (hk : NegSobolev (1 / 8) k)
    (he : MoT.S03F1.comp deletedPlane (fun z => 1 / z)
      (restrictField deletedPlane h) = restrictField deletedPlane k) :
    ∃ H : HMinusOne, scalarPlane H = h := by
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  let t : PlaneTest := ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
  obtain ⟨B, hB, hb⟩ := compact_multiplier_norm t
  obtain ⟨C, hC, hc⟩ := local_round_bound hh χ.hasCompactSupport
  obtain ⟨D, hD, hd⟩ := local_round_bound hk (isCompact_closedBall (0 : ℂ) 1)
  apply scalar_of_ground_bound
  refine ⟨C * B + D * (1 + B), fun φ => ?_⟩
  generalize hφ₀ : P10.mulTestCLM t t.contDiff φ = φ₀
  let φ₁ := φ - φ₀
  have hs₀ : tsupport φ₀ ⊆ tsupport χ := by
    rw [← hφ₀]
    exact tsupport_mul_subset_right
  have hs₁ : tsupport φ₁ ⊆ {z | 1 ≤ ‖z‖} := by
    dsimp only [φ₁]
    rw [← hφ₀]
    exact cutoff_complement_support χ le_rfl φ
  obtain ⟨ψ, hψ, hψb, hv, hn⟩ := inverse_test φ₁ hs₁
  have hs₁' : tsupport φ₁ ⊆ points deletedPlane := by
    intro z hz
    apply (MoT.S03F3.mem_deleted z).2
    intro hz0
    have : (1 : ℝ) ≤ ‖z‖ := hs₁ hz
    norm_num [hz0] at this
  have hpair := inverse_pairing he φ₁ ψ hs₁' hψ hv
  have hb₀ : ‖hOneTest φ₀‖ ≤ B * ‖hOneTest φ‖ := by
    rw [← hφ₀]
    exact hb φ
  have hn₁ : ‖hOneTest φ₁‖ ≤ (1 + B) * ‖hOneTest φ‖ := test_complement_norm φ φ₀ B hb₀
  rw [pair_ground_split h φ φ₀, hpair]
  calc
    _ ≤ ‖h (groundTest φ₀)‖ + ‖k (groundTest ψ)‖ := norm_add_le _ _
    _ ≤ C * ‖hOneTest φ₀‖ + D * ‖hOneTest ψ‖ := add_le_add (hc φ₀ hs₀) (hd ψ hψb)
    _ ≤ C * (B * ‖hOneTest φ‖) + D * ((1 + B) * ‖hOneTest φ‖) := by
      rw [hn]
      exact add_le_add (mul_le_mul_of_nonneg_left hb₀ hC)
        (mul_le_mul_of_nonneg_left hn₁ hD)
    _ = _ := by ring

end CriticalFK.P11
