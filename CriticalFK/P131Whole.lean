import CriticalFK.P131Data
import CriticalFK.S06StatementsImages
import CriticalFK.P131Arc

/-! P131: U4.7-whole. The whole circle lies within the common networks of both ends, with the full perimeter as tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

theorem circle_ball : boundaryCircle ⊆ Metric.closedBall 0 1 := fun z hz => by
  rw [mem_closedBall_zero_iff]; exact le_of_eq hz

/-- The bound of the whole boundary. -/
def wholeH (H : ℝ → StripField → ℝ≥0∞) (γ : ℝ) (d : DiskState) : ℝ≥0∞ :=
  H γ (unitField γ (per d) d.1) * ENNReal.ofReal (per d ^ S06.beta γ)

theorem measurable_wholeH {H : ℝ → StripField → ℝ≥0∞} (mH : ∀ γ, Measurable (H γ)) (γ : ℝ) : Measurable (wholeH H γ) :=
  ((mH γ).comp ((measurable_unitField γ).comp (measurable_per.prodMk measurable_fst))).mul
    (measurable_per.pow_const _).ennreal_ofReal

theorem whole_bound (h6 : U4_6_pullback_repaired) (D : Data γ s) (hγ : γ ∈ Ioc gamma0 2) {θ : ℝ} (hθ : 0 < θ)
    {K : StripField → ℝ≥0∞} (acc : ∀ᵐ h ∂fieldLaw γ s, ∀ T > K h, AccessBoundLocal γ θ s h (stripLength γ h) T) :
    ∀ᵐ d ∂diskLaw γ s, ImageBound γ d.1 boundaryCircle (K d.1 * ENNReal.ofReal (s ^ S06.beta γ)) := by
  have := D.prob
  have L : LocGFF quantumStrip ((diskLaw γ s).map Prod.fst) := D.fst ▸ D.stripLoc
  have hp := pull h6 (P := diskLaw γ s) (γ := γ) (h := Prod.fst) (g := Prod.fst) measurable_fst measurable_fst L L (Ψ := fun _ => id)
    (Eventually.of_forall fun _ => ⟨differentiableOn_id, bijOn_id _⟩) (fun z => measurable_const)
    (Eventually.of_forall fun d => (chg_id γ d.1).symm)
  have acc' : ∀ᵐ d ∂diskLaw γ s, ∀ T > K d.1, AccessBoundLocal γ θ s d.1 (stripLength γ d.1) T :=
    ae_of_ae_map measurable_fst.aemeasurable (D.fst.symm ▸ acc)
  filter_upwards [hp, acc', D.circle, D.length] with d h1 h2 h3 h4
  obtain ⟨c, h1⟩ := h1 id fun _ _ => rfl
  have hb := Real.rpow_pos_of_pos D.s_pos (S06.beta γ)
  refine imageBound_scale circle_ball (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top fun T hT => ?_
  have hα : 0 ≤ alpha γ θ := mul_nonneg hθ.le (beta_pos D.pos).le
  have h5 := image_bound hγ hα (h2 T hT) (A := id) continuousOn_id (mapsTo_id _) c h1 (A₀ := boundaryCircle) (τ := 1) circle_ball
    fun y hy ε hε => by
      obtain ⟨x, hx, hx'⟩ := exists_real (O := Metric.ball y ε) Metric.isOpen_ball ⟨y, Metric.mem_ball_self hε, hy⟩
      refine ⟨stripBoundary x, strip_flat x, ?_, ?_⟩
      · show dist (bd x) y < ε
        rw [bd_ne hx]; exact hx'
      · refine ENNReal.div_le_of_le_mul ?_
        rw [one_mul, ← h3.2.1, h4, Measure.map_apply measurable_compactify MeasurableSet.univ]
        exact measure_mono (subset_univ _)
  rwa [ENNReal.one_rpow, mul_one] at h5

/-- The moment at perimeter `s` from the one at perimeter one. -/
theorem moment_scale (hs : 0 < s) {M C : ℝ} (hM : 0 < M) {μ : Measure StripField} {K : StripField → ℝ≥0∞} (mK : Measurable K)
    (h : ∫⁻ h, K h ^ M ∂μ ≤ ENNReal.ofReal C) (b : ℝ) :
    ∫⁻ h, (K h * ENNReal.ofReal (s ^ b)) ^ M ∂μ ≤ ENNReal.ofReal (C * s ^ (b * M)) := by
  have hb := Real.rpow_pos_of_pos hs b
  have e : ENNReal.ofReal (s ^ b) ^ M = ENNReal.ofReal (s ^ (b * M)) := by
    rw [ENNReal.ofReal_rpow_of_pos hb, ← Real.rpow_mul hs.le]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hM.le, e]
  rw [lintegral_mul_const _ (mK.pow_const M), ENNReal.ofReal_mul' (Real.rpow_nonneg hs.le _)]
  exact mul_le_mul_left h _

theorem U4_7_whole_of (e : S06.E4_1) (m : S06.U4_10_moments) (h6 : S06.U4_6_pullback_repaired) (h1 : S04.L4_4_joint)
    (h2 : S04.L4_4_limit) : S06.U4_7_whole := by
  intro M hM
  obtain ⟨θ, hθ, γ₀, hγ₀, C, hC, H, mH, h⟩ := access e m h1 h2 hM
  refine ⟨γ₀, hγ₀, C, hC, wholeH H, measurable_wholeH mH, fun γ hγ s hs => ?_⟩
  obtain ⟨D, a, b⟩ := h γ hγ s hs
  have mu : Measurable fun h => H γ (unitField γ s h) := (mH γ).comp ((measurable_unitField γ).comp measurable_prodMk_left)
  have ew : ∀ᵐ d ∂diskLaw γ s, wholeH H γ d = H γ (unitField γ s d.1) * ENNReal.ofReal (s ^ S06.beta γ) :=
    D.circle.mono fun d hd => by rw [wholeH, per_eq hs hd]
  constructor
  · filter_upwards [whole_bound h6 D ⟨hγ₀.1.trans hγ.1, hγ.2⟩ (by linarith [hθ.1]) b, ew] with d h3 h4
    rw [h4]; exact h3
  · unfold S06.moment
    rw [lintegral_congr_ae (ew.mono fun d hd => congrArg (· ^ M) hd)]
    have e2 : ∫⁻ d, (H γ (unitField γ s d.1) * ENNReal.ofReal (s ^ S06.beta γ)) ^ M ∂diskLaw γ s =
        ∫⁻ h, (H γ (unitField γ s h) * ENNReal.ofReal (s ^ S06.beta γ)) ^ M ∂fieldLaw γ s := by
      rw [← D.fst, lintegral_map ((mu.mul_const _).pow_const M) measurable_fst]
    show ∫⁻ d, (H γ (unitField γ s d.1) * ENNReal.ofReal (s ^ S06.beta γ)) ^ M ∂diskLaw γ s ≤ _
    rw [e2]; exact moment_scale hs hM mu a _

end CriticalFK.P131
