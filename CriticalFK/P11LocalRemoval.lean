import CriticalFK.P11Background
import CriticalFK.P11PoleCharts
import CriticalFK.P10PointRemoval

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P11
open ST2 Lib.N2_3 Lib.N25_1Fin InteractingSLE.Sec6

theorem cutTest_support (p : ℂ) (r : ℝ) (φ : PlaneTest) :
    tsupport (P10.cutTest p r φ) ⊆ tsupport φ := by
  by_cases hr : 0 < r ∧ r < 1
  · unfold P10.cutTest
    rw [dif_pos hr]
    exact tsupport_mul_subset_left
  · simp [P10.cutTest, hr]

def windowCut {U : Window} (p : ℂ) (r : ℝ) (φ : Test U) : Test U :=
  asTest U (P10.cutTest p r (planeTest φ))

theorem windowCut_apply {U : Window} (p : ℂ) (r : ℝ) (φ : Test U) (z : ℂ) :
    windowCut p r φ z = P10.cutTest p r (planeTest φ) z :=
  congrFun (coe_asTest _ ((cutTest_support p r _).trans φ.tsupport_subset)) z

theorem windowCut_support {U : Window} (p : ℂ) (r : ℝ) (φ : Test U) :
    tsupport (windowCut p r φ) ⊆ tsupport φ := by
  rw [show (windowCut p r φ : ℂ → ℝ) = P10.cutTest p r (planeTest φ) from
    funext (windowCut_apply p r φ)]
  exact cutTest_support p r (planeTest φ)

theorem windowCut_plane {U : Window} (p : ℂ) (r : ℝ) (φ : Test U) :
    planeTest (windowCut p r φ) = P10.cutTest p r (planeTest φ) := by
  ext z
  exact windowCut_apply p r φ z

theorem planeEnergy_on_compact {K : Set ℂ} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : PlaneTest, tsupport φ ⊆ K →
      planeEnergy φ ≤ B * ‖hOneTest φ‖ ^ 2 := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let t : PlaneTest := ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
  obtain ⟨B, hB, hb⟩ := compact_mul_energy t
  refine ⟨B, hB, fun φ hφ => ?_⟩
  have he : P10.mulTestCLM t t.contDiff φ = φ := by
    ext z
    change φ z * χ z = φ z
    by_cases hz : z ∈ tsupport φ
    · rw [χ.one_of_mem_closedBall (show dist z 0 ≤ χ.rIn from
        (hR (hφ hz)).le.trans (le_max_left _ _)), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  simpa only [he] using hb φ

theorem windowCut_pair_tendsto {U : Window} {h : Fld U} (hh : NegSobolev (1 / 8) h)
    (p : ℂ) (φ : Test U) :
    Tendsto (fun r => h (windowCut p r φ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := hh (tsupport φ) φ.tsupport_subset φ.hasCompactSupport
  obtain ⟨B, hB, hb⟩ := planeEnergy_on_compact φ.hasCompactSupport
  let D := (2 * Real.pi) ^ 2 * (4 * Real.pi ^ 2) ^ (1 / 8 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbound (r : ℝ) : (h (windowCut p r φ)) ^ 2 ≤
      C * D * B * ‖hOneTest (P10.cutTest p r (planeTest φ))‖ ^ 2 := by
    have h1 := hc (windowCut p r φ) (windowCut_support p r φ)
    have he : (windowCut p r φ : ℂ → ℝ) = P10.cutTest p r (planeTest φ) :=
      funext (windowCut_apply p r φ)
    rw [he] at h1
    calc
      _ ≤ C * sobolevSq (1 / 8) (P10.cutTest p r (planeTest φ)) := h1
      _ ≤ C * (D * planeEnergy (P10.cutTest p r (planeTest φ))) :=
        mul_le_mul_of_nonneg_left (sobolev_energy_bound _ (by norm_num) (by norm_num)) hC.le
      _ ≤ C * (D * (B * ‖hOneTest (P10.cutTest p r (planeTest φ))‖ ^ 2)) := by
        gcongr
        exact hb _ (cutTest_support p r _)
      _ = _ := by ring
  have ht := ((P10.cutTest_tendsto p (planeTest φ)).norm.pow 2).const_mul (C * D * B)
  have hs : Tendsto (fun r => (h (windowCut p r φ)) ^ 2) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hbound (by simpa using ht)
  have hnorm := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  change Tendsto (fun r => Real.sqrt ((h (windowCut p r φ)) ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt 0)) at hnorm
  apply tendsto_zero_iff_norm_tendsto_zero.2
  simpa only [Function.comp_apply, Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using! hnorm

theorem scalar_cut_tendsto (H : HMinusOne) (p : ℂ) (φ : PlaneTest) :
    Tendsto (fun r => scalarPlane H (P10.cutTest p r φ)) (𝓝[>] 0) (𝓝 0) := by
  have he (r : ℝ) : dividedTest (P10.cutTest p r φ) = P10.cutTest p r (dividedTest φ) := by
    by_cases hr : 0 < r ∧ r < 1
    · ext z
      rw [dividedTest_apply, P10.cutTest_apply p hr, P10.cutTest_apply p hr, dividedTest_apply]
      ring
    · simp only [P10.cutTest, dif_neg hr]
      ext z
      rw [dividedTest_apply]
      simp
  have hex : (fun r => scalarPlane H (P10.cutTest p r φ)) =
      fun r => H (hOneTest (P10.cutTest p r (dividedTest φ))) := by
    funext r
    rw [scalarPlane_spec H _, he]
  rw [hex]
  simpa only [map_zero, Function.comp_apply] using!
    H.continuous.continuousAt.tendsto.comp (P10.cutTest_tendsto p (dividedTest φ))

theorem localField_cut_tendsto (q : ℝ) (H : HMinusOne) (p : ℂ) (φ : PlaneTest) :
    Tendsto (fun r => localField q H (P10.cutTest p r φ)) (𝓝[>] 0) (𝓝 0) := by
  have hb : NegSobolev (1 / 8) (regular ⊤ (background q)) := by
    exact MoT.S15O3.neg_l2 (MoT.S15O3.l2_cont (background_continuous q).continuousOn) (by norm_num)
  have ht := windowCut_pair_tendsto hb p φ
  have he (r : ℝ) : windowCut p r φ = P10.cutTest p r φ := by
    ext z
    exact windowCut_apply p r φ z
  simp_rw [he] at ht
  simpa only [add_zero] using! (scalar_cut_tendsto H p φ).add ht

theorem localField_remove_point {q : ℝ} {H : HMinusOne} {V : Window} {k : Fld V}
    (hk : NegSobolev (1 / 8) k) (p : ℂ)
    (he : ∀ φ : Test V, p ∉ tsupport φ →
      restrictField V (localField q H) φ = k φ) :
    restrictField V (localField q H) = k := by
  ext φ
  have hh : Tendsto (fun r => restrictField V (localField q H) (windowCut p r φ))
      (𝓝[>] 0) (𝓝 0) := by
    have ht := localField_cut_tendsto q H p (planeTest φ)
    convert ht using 1
    funext r
    rw [Lib.N21_2Fin.restrict_eval (show V ≤ ⊤ from le_top) (localField q H)
      (windowCut p r φ) (planeTest (windowCut p r φ)) rfl, windowCut_plane]
  have hl := hh.sub (windowCut_pair_tendsto hk p φ)
  have heq : (fun r => restrictField V (localField q H) (windowCut p r φ) - k (windowCut p r φ))
      =ᶠ[𝓝[>] 0] fun _ => restrictField V (localField q H) φ - k φ := by
    filter_upwards [small_radii] with r hr
    have hs : p ∉ tsupport (φ - windowCut p r φ : Test V) := by
      have hc := P10.cutTest_away p hr (planeTest φ)
      have he : ((φ - windowCut p r φ : Test V) : ℂ → ℝ) =
          (planeTest φ - P10.cutTest p r (planeTest φ) : PlaneTest) := by
        funext z
        change φ z - windowCut p r φ z = φ z - P10.cutTest p r (planeTest φ) z
        rw [windowCut_apply]
      rwa [he]
    have h := he (φ - windowCut p r φ) hs
    rw [map_sub, map_sub] at h
    linarith
  have hz : restrictField V (localField q H) φ - k φ = 0 := by
    have ht : Tendsto (fun _ : ℝ => restrictField V (localField q H) φ - k φ)
        (𝓝[>] 0) (𝓝 0) := by simpa only [sub_zero] using hl.congr' heq
    exact tendsto_nhds_unique tendsto_const_nhds ht
  exact sub_eq_zero.1 hz

end CriticalFK.P11
