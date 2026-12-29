import CriticalFK.P205Max

/-! P205: the fixed point on the circle which solves the Dirichlet problem between two
boundary continua. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal
namespace CriticalFK.P205

theorem pois_zero_eq (G : ℂ → ℝ) : pois G 0 = Real.circleAverage G 0 1 := by
  refine Real.circleAverage_congr_sphere fun w hw => ?_
  have h1 : ‖w‖ = 1 := by simpa using hw
  simp [poissonKernel_def, h1]

/-- **Harnack's lower bound** against the value at the centre. -/
theorem harnack {G : ℂ → ℝ} (hG : Data G) (h0 : ∀ w ∈ sphere (0:ℂ) 1, 0 ≤ G w) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) : (1 - ‖z‖) / (1 + ‖z‖) * pois G 0 ≤ pois G z := by
  rw [pois_zero_eq, ← smul_eq_mul, ← Real.circleAverage_smul]
  refine Real.circleAverage_mono ?_ (kernel_integrable hG hz) fun w hw => ?_
  · exact (hG.mul ((1 - ‖z‖) / (1 + ‖z‖))).circleIntegrable zero_le_one
  · rw [abs_one] at hw
    have h1 := le_re_herglotzRieszKernel (c := (0:ℂ)) (R := 1) hw hz
    have h2 := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := (0:ℂ)) (w := z)) w
    simp only [Pi.smul_apply, Pi.smul_apply', smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (h0 w hw)
    rw [h2]
    simpa [herglotzRieszKernel_def] using h1

variable {p q : ℂ → ℂ} {γ : ℂ → ℝ}

/-- The operator on the circle. -/
def loopOp (p q : ℂ → ℂ) (γ : ℂ → ℝ) (ε : ℝ) (G : ℂ → ℝ) (w : ℂ) : ℝ :=
  pois (fun ζ => pois G (q ζ)) (p w) + ε * pois G 0 * γ w

theorem data_comp {G : ℂ → ℝ} (hG : Data G) (hq : ContinuousOn q (sphere 0 1))
    (hq' : ∀ w ∈ sphere (0:ℂ) 1, q w ∈ ball (0:ℂ) 1) : Data fun ζ => pois G (q ζ) :=
  ContinuousOn.comp (g := pois G) (f := q) (t := ball (0:ℂ) 1)
    (fun z hz => (pois_harmonic hG z hz).1.continuousAt.continuousWithinAt) hq hq'

theorem zero_ball : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos

theorem loopOp_data (hp : ContinuousOn p (sphere 0 1)) (hp' : ∀ w ∈ sphere (0:ℂ) 1, p w ∈ ball (0:ℂ) 1)
    (hq : ContinuousOn q (sphere 0 1)) (hq' : ∀ w ∈ sphere (0:ℂ) 1, q w ∈ ball (0:ℂ) 1)
    (hγ : Data γ) (ε : ℝ) {G : ℂ → ℝ} (hG : Data G) : Data (loopOp p q γ ε G) :=
  (data_comp (data_comp hG hq hq') hp hp').add (hγ.mul (ε * pois G 0))

theorem loopOp_lin (hp' : ∀ w ∈ sphere (0:ℂ) 1, p w ∈ ball (0:ℂ) 1)
    (hq : ContinuousOn q (sphere 0 1)) (hq' : ∀ w ∈ sphere (0:ℂ) 1, q w ∈ ball (0:ℂ) 1)
    (ε c : ℝ) {G K : ℂ → ℝ} (hG : Data G) (hK : Data K) {w : ℂ} (hw : w ∈ sphere (0:ℂ) 1) :
    loopOp p q γ ε (fun ζ => G ζ + c * K ζ) w = loopOp p q γ ε G w + c * loopOp p q γ ε K w := by
  unfold loopOp
  have h1 : ∀ z ∈ ball (0:ℂ) 1, pois (fun ζ => G ζ + c * K ζ) z = pois G z + c * pois K z :=
    fun z hz => by rw [pois_add hG (hK.mul c) hz, pois_smul]
  rw [pois_congr (G := fun ζ => pois (fun ζ => G ζ + c * K ζ) (q ζ))
      (K := fun ζ => pois G (q ζ) + c * pois K (q ζ)) (fun ζ hζ => h1 _ (hq' ζ hζ)),
    pois_add (data_comp hG hq hq') ((data_comp hK hq hq').mul c) (hp' w hw), pois_smul,
    h1 0 zero_ball]
  ring

theorem loopOp_nonneg (hp' : ∀ w ∈ sphere (0:ℂ) 1, p w ∈ ball (0:ℂ) 1)
    (hq : ContinuousOn q (sphere 0 1)) (hq' : ∀ w ∈ sphere (0:ℂ) 1, q w ∈ ball (0:ℂ) 1)
    {c ε : ℝ} (hc : ∀ w ∈ sphere (0:ℂ) 1, c ≤ (1 - ‖q w‖) / (1 + ‖q w‖))
    (hε : ∀ w ∈ sphere (0:ℂ) 1, -c ≤ ε * γ w) {G : ℂ → ℝ} (hG : Data G)
    (h0 : ∀ w ∈ sphere (0:ℂ) 1, 0 ≤ G w) {w : ℂ} (hw : w ∈ sphere (0:ℂ) 1) :
    0 ≤ loopOp p q γ ε G w := by
  have h1 : 0 ≤ pois G 0 := pois_nonneg hG h0 zero_ball
  have h2 : c * pois G 0 ≤ pois (fun ζ => pois G (q ζ)) (p w) := by
    rw [← pois_const (c * pois G 0) (hp' w hw)]
    refine pois_mono (data_const _) (data_comp hG hq hq') (fun ζ hζ => ?_) (hp' w hw)
    exact (mul_le_mul_of_nonneg_right (hc ζ hζ) h1).trans (harnack hG h0 (hq' ζ hζ))
  have h3 := mul_le_mul_of_nonneg_right (hε w hw) h1
  unfold loopOp
  nlinarith

theorem loopOp_const (hp' : ∀ w ∈ sphere (0:ℂ) 1, p w ∈ ball (0:ℂ) 1)
    (hq' : ∀ w ∈ sphere (0:ℂ) 1, q w ∈ ball (0:ℂ) 1) (ε M : ℝ) {w : ℂ}
    (hw : w ∈ sphere (0:ℂ) 1) : loopOp p q γ ε (fun _ => M) w = M * (1 + ε * γ w) := by
  unfold loopOp
  rw [pois_congr (G := fun ζ => pois (fun _ => M) (q ζ)) (K := fun _ => M)
    (fun ζ hζ => pois_const M (hq' ζ hζ)), pois_const _ (hp' w hw), pois_const _ zero_ball]
  ring

/-- **The fixed point.** -/
theorem exists_fixed (hp : ContinuousOn p (sphere 0 1))
    (hp' : ∀ w ∈ sphere (0:ℂ) 1, p w ∈ ball (0:ℂ) 1)
    (hq : ContinuousOn q (sphere 0 1)) (hq' : ∀ w ∈ sphere (0:ℂ) 1, q w ∈ ball (0:ℂ) 1)
    (hγ : Data γ) (hγ0 : ∀ w ∈ sphere (0:ℂ) 1, γ w < 0) {r : ℂ → ℝ} (hr : Data r) :
    ∃ ε : ℝ, ∃ G, Data G ∧ ∀ w ∈ sphere (0:ℂ) 1, G w = r w + loopOp p q γ ε G w := by
  classical
  have hS : IsCompact (sphere (0:ℂ) 1) := isCompact_sphere 0 1
  have h1S : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
  -- the constants
  have hqpos : ∀ w ∈ sphere (0:ℂ) 1, 0 < (1 - ‖q w‖) / (1 + ‖q w‖) := fun w hw => by
    have := mem_ball_zero_iff.1 (hq' w hw)
    exact div_pos (by linarith) (by positivity)
  obtain ⟨w₁, hw₁, hm₁⟩ := hS.exists_isMinOn ⟨1, h1S⟩
    (f := fun w => (1 - ‖q w‖) / (1 + ‖q w‖))
    ((continuousOn_const.sub hq.norm).div (continuousOn_const.add hq.norm) fun w _ => by positivity)
  obtain ⟨w₂, hw₂, hm₂⟩ := hS.exists_isMinOn ⟨1, h1S⟩ hγ
  obtain ⟨w₃, hw₃, hm₃⟩ := hS.exists_isMaxOn ⟨1, h1S⟩ hγ
  set c := (1 - ‖q w₁‖) / (1 + ‖q w₁‖) with hc
  have hc0 : 0 < c := hqpos w₁ hw₁
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).2 (by linarith [norm_nonneg (q w₁)])
  have hc' : ∀ w ∈ sphere (0:ℂ) 1, c ≤ (1 - ‖q w‖) / (1 + ‖q w‖) := fun w hw => hm₁ hw
  set ε := c / -γ w₂ with hε
  have hγ2 : 0 < -γ w₂ := neg_pos.2 (hγ0 w₂ hw₂)
  have hε0 : 0 < ε := div_pos hc0 hγ2
  have hε' : ∀ w ∈ sphere (0:ℂ) 1, -c ≤ ε * γ w := fun w hw => by
    have h1 : γ w₂ ≤ γ w := hm₂ hw
    have h2 : ε * γ w₂ = -c := by
      rw [hε, div_mul_eq_mul_div, div_eq_iff hγ2.ne']; ring
    nlinarith
  set k : ℝ := 1 + ε * γ w₃ with hk
  have hk0 : 0 ≤ k := by have := hε' w₃ hw₃; linarith
  have hk1 : k < 1 := by have := mul_neg_of_pos_of_neg hε0 (hγ0 w₃ hw₃); linarith
  have hkw : ∀ w ∈ sphere (0:ℂ) 1, 1 + ε * γ w ≤ k := fun w hw => by
    have : γ w ≤ γ w₃ := hm₃ hw
    nlinarith
  -- the bound
  have hbound : ∀ G, Data G → ∀ M : ℝ, 0 ≤ M → (∀ w ∈ sphere (0:ℂ) 1, |G w| ≤ M) →
      ∀ w ∈ sphere (0:ℂ) 1, |loopOp p q γ ε G w| ≤ k * M := by
    intro G hG M hM hGM w hw
    have h1 : loopOp p q γ ε (fun _ => M) w ≤ k * M := by
      rw [loopOp_const hp' hq' ε M hw, mul_comm]
      exact mul_le_mul_of_nonneg_right (hkw w hw) hM
    have h2 := loopOp_nonneg hp' hq hq' hc' hε' ((data_const M).add (hG.mul (-1)))
      (fun ζ hζ => by have := (abs_le.1 (hGM ζ hζ)).2; linarith) hw
    have h3 := loopOp_nonneg hp' hq hq' hc' hε' ((data_const M).add (hG.mul 1))
      (fun ζ hζ => by have := (abs_le.1 (hGM ζ hζ)).1; linarith) hw
    rw [loopOp_lin hp' hq hq' ε _ (data_const M) hG hw] at h2 h3
    rw [abs_le]
    constructor <;> linarith
  -- the contraction
  let E := C(sphere (0:ℂ) 1, ℝ)
  have : CompactSpace (sphere (0:ℂ) 1) := isCompact_iff_compactSpace.1 hS
  let ex : E → ℂ → ℝ := fun G z => if h : z ∈ sphere (0:ℂ) 1 then G ⟨z, h⟩ else 0
  have hex : ∀ (G : E) (z : sphere (0:ℂ) 1), ex G z = G z := fun G z => dite_eq_left z.2
  have hexD : ∀ G : E, Data (ex G) := fun G => by
    show ContinuousOn (ex G) (sphere 0 1)
    rw [continuousOn_iff_continuous_domRestrict]
    have : (sphere (0:ℂ) 1).domRestrict (ex G) = G := funext fun z => hex G z
    rw [this]; exact G.continuous
  let Φ : E → E := fun G => ⟨fun z => r z + loopOp p q γ ε (ex G) z,
    continuousOn_iff_continuous_domRestrict.1 (hr.add (loopOp_data hp hp' hq hq' hγ ε (hexD G)))⟩
  have hΦ : ContractingWith ⟨k, hk0⟩ Φ := by
    refine ⟨by exact_mod_cast hk1, LipschitzWith.of_dist_le_mul fun G K => ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro z
    have h1 : ∀ w ∈ sphere (0:ℂ) 1, |ex G w + (-1) * ex K w| ≤ dist G K := fun w hw => by
      have h2 := ContinuousMap.dist_apply_le_dist (f := G) (g := K) ⟨w, hw⟩
      rw [Real.dist_eq, ← hex G ⟨w, hw⟩, ← hex K ⟨w, hw⟩] at h2
      rwa [neg_one_mul, ← sub_eq_add_neg]
    have h3 := hbound _ ((hexD G).add ((hexD K).mul (-1))) _ dist_nonneg h1 z z.2
    rw [loopOp_lin hp' hq hq' ε _ (hexD G) (hexD K) z.2] at h3
    rw [Real.dist_eq]
    show |r z + loopOp p q γ ε (ex G) z - (r z + loopOp p q γ ε (ex K) z)| ≤ k * dist G K
    refine le_trans (le_of_eq ?_) h3
    congr 1; ring
  refine ⟨ε, ex (ContractingWith.fixedPoint Φ hΦ), hexD _, fun w hw => ?_⟩
  have h1 := hΦ.fixedPoint_isFixedPt
  have h2 := congrArg (fun G : E => G ⟨w, hw⟩) h1
  rw [hex _ ⟨w, hw⟩]
  exact h2.symm

end CriticalFK.P205
