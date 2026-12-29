import CriticalFK.P231Point
import CriticalFK.P230Valid
import CriticalFK.P49PointRemoval
import CriticalFK.P639Trans

/-! P1967, part 1: **a field of the Sobolev class H^(-1) of the sphere, read in a conformal chart of the disk, has no part concentrated at a point**. No measures:
tests which are cut off at the scale ε are bounded in H^1 (the Dirichlet energy does not change with the scale) and their supports shrink to a point,
so they tend to 0 weakly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1967
open ST2 S11

/-! ### Weak convergence -/

/-- Bounded jets with supports which shrink to a point tend to 0 weakly. -/
theorem weak_zero (H : HMinusOne) {T : ℝ → PlaneTest} {M L : ℝ} {w₀ : ℂ}
    (hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ w, w ∉ Metric.closedBall w₀ (L * ε) → roundJet (T ε) w = 0)
    (hM : ∀ᶠ ε : ℝ in 𝓝[>] 0, ‖hOneTest (T ε)‖ ≤ M) :
    Tendsto (fun ε => H (hOneTest (T ε))) (𝓝[>] 0) (𝓝 0) := by
  let : CompleteSpace HOne :=
    (Submodule.isClosed_topologicalClosure (Submodule.span ℝ (Set.range jetLp))).completeSpace_coe
  let g : HOne := (InnerProductSpace.toDual ℝ HOne).symm H
  have hg : ∀ u : HOne, H u = inner ℝ (g : JetSpace) (u : JetSpace) := fun u =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := u) (y := H)).symm
  let G : JetSpace := (g : JetSpace)
  have mG : MemLp G 2 volume := Lp.memLp G
  have hM0 : 0 ≤ |M| + 1 := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη0 : 0 < δ / (2 * (|M| + 1)) := by positivity
  obtain ⟨κ, hκ, hG⟩ := mG.eLpNorm_indicator_le one_le_two ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hη0)
  have vol : ∀ᶠ ε : ℝ in 𝓝[>] 0, volume (Metric.closedBall w₀ (L * ε)) ≤ κ := by
    have h1 : Tendsto (fun ε : ℝ => volume (Metric.closedBall w₀ (L * ε))) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ε : ℝ => ENNReal.ofReal (L * ε) ^ 2 * (NNReal.pi : ℝ≥0∞)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (L * 0) ^ 2 * (NNReal.pi : ℝ≥0∞))) := by
        refine ENNReal.Tendsto.mul_const ?_ (Or.inr ENNReal.coe_ne_top)
        refine ((ENNReal.continuous_pow 2).tendsto _).comp (ENNReal.tendsto_ofReal ?_)
        exact (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul L
      simpa [Complex.volume_closedBall] using h2
    exact (h1.eventually (gt_mem_nhds hκ)).mono fun _ h => h.le
  filter_upwards [hs, hM, vol] with ε h1 h2 h3
  set B := Metric.closedBall w₀ (L * ε)
  have mB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have mi : MemLp (B.indicator G) 2 volume := mG.indicator mB
  have e : inner ℝ G (jetLp (T ε)) = inner ℝ (mi.toLp _) (jetLp (T ε)) := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    have h5 : (jetLp (T ε) : ℂ → EuclideanSpace ℝ (Fin 3)) =ᵐ[volume] roundJet (T ε) := by
      rw [jetLp, dite_eq_left (roundJet_memLp _)]; exact (roundJet_memLp _).coeFn_toLp
    filter_upwards [mi.coeFn_toLp, h5] with z h6 h7
    rw [h6, h7]
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
    · rw [h1 z hz, inner_zero_right, inner_zero_right]
  have h4 : ‖mi.toLp _‖ ≤ δ / (2 * (|M| + 1)) := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hη0.le (hG B mB h3)
  rw [dist_zero_right, hg]
  change ‖inner ℝ G (jetLp (T ε))‖ < δ
  rw [e]
  have h8 : ‖jetLp (T ε)‖ ≤ |M| + 1 := (show ‖hOneTest (T ε)‖ ≤ |M| + 1 by linarith [le_abs_self M])
  calc _ ≤ ‖mi.toLp _‖ * ‖jetLp (T ε)‖ := norm_inner_le_norm _ _
    _ ≤ δ / (2 * (|M| + 1)) * (|M| + 1) := mul_le_mul h4 h8 (norm_nonneg _) hη0.le
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

/-- The energy of a test of height C₀, slope C₁/ε and radius L·ε is bounded. -/
theorem energy_bound {T : PlaneTest} {C₀ C₁ L ε : ℝ} {w₀ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1) (h0 : ∀ w, |T w| ≤ C₀)
    (h1 : ∀ w, ‖fderiv ℝ (fun w => T w) w‖ ≤ C₁ / ε) (hs : ∀ w, w ∉ Metric.closedBall w₀ (L * ε) → T w = 0) (hL : 0 ≤ L) :
    (∀ w, w ∉ Metric.closedBall w₀ (L * ε) → roundJet T w = 0) ∧ ‖hOneTest T‖ ≤ Real.sqrt ((4 * C₀ ^ 2 + C₁ ^ 2) * (Real.pi * L ^ 2)) := by
  have hC0 : 0 ≤ C₀ := (abs_nonneg _).trans (h0 0)
  have hC1 : 0 ≤ C₁ / ε := (norm_nonneg _).trans (h1 0)
  set B := Metric.closedBall w₀ (L * ε)
  have hd : ∀ w, w ∉ B → fderiv ℝ (fun w => T w) w = 0 := fun w hw => by
    have h3 : (fun w => T w) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw] with v hv using hs v hv
    rw [h3.fderiv_eq]; simp
  constructor
  · intro w hw
    ext i
    fin_cases i <;> simp [roundJet, hs w hw, hd w hw]
  · refine Real.le_sqrt_of_sq_le ?_
    let F : ℂ → ℝ := fun z => ground z * T z ^ 2 + ‖fderiv ℝ (fun w => T w) z‖ ^ 2
    have e : ‖hOneTest T‖ ^ 2 = ∫ z in B, F z := by
      rw [P49.hOneTest_norm_energy, ← integral_add (P49.test_mass_integrable T) (P49.test_gradient_integrable T)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      show ground z * T z ^ 2 + ‖fderiv ℝ (fun w => T w) z‖ ^ 2 = 0
      rw [hs z hz, hd z hz]; simp
    have hF : ∀ z ∈ B, ‖F z‖ ≤ 4 * C₀ ^ 2 + (C₁ / ε) ^ 2 := fun z _ => by
      have g0 := (P10.ground_pos z).le
      have h4 : T z ^ 2 ≤ C₀ ^ 2 := sq_le_sq' (abs_le.1 (h0 z)).1 (abs_le.1 (h0 z)).2
      have h5 : ‖fderiv ℝ (fun w => T w) z‖ ^ 2 ≤ (C₁ / ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h1 z) 2
      have h6 : 0 ≤ F z := by positivity
      rw [Real.norm_of_nonneg h6]
      have h7 : ground z * T z ^ 2 ≤ 4 * C₀ ^ 2 := mul_le_mul (P49.ground_le_four z) h4 (sq_nonneg _) (by norm_num)
      exact add_le_add h7 h5
    have hfin : volume B < ⊤ := measure_closedBall_lt_top
    have h8 := norm_setIntegral_le_of_norm_le_const hfin hF
    have hv : volume.real B = Real.pi * (L * ε) ^ 2 := by
      rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
      simp [mul_comm]
    rw [e]
    refine (le_abs_self _).trans (h8.trans ?_)
    rw [hv]
    have : (4 * C₀ ^ 2 + (C₁ / ε) ^ 2) * (Real.pi * (L * ε) ^ 2) = (4 * C₀ ^ 2 * ε ^ 2 + C₁ ^ 2) * (Real.pi * L ^ 2) := by
      field_simp
    rw [this]
    have h9 : ε ^ 2 ≤ 1 := by nlinarith
    have : 4 * C₀ ^ 2 * ε ^ 2 ≤ 4 * C₀ ^ 2 := by nlinarith [sq_nonneg C₀]
    gcongr

end CriticalFK.P1967
