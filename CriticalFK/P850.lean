import CriticalFK.P850Lim
import CriticalFK.P850Spun
import CriticalFK.P99Joint
import CriticalFK.P604Plan

/-! P850: `P604.Gap7`, the left side of `S49.E1_polar` as `γ → 2`, and the area at 2 after the turn. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P850
open S04 S49
attribute [local irreducible] chg seen

theorem scale_lim (hu : U4_2_unit_limit) : Tendsto boundaryScale (𝓝[<] (2 : ℝ)) (𝓝 (boundaryScale 2)) := by
  have e : boundaryScale 2 = boundaryScaleCritical := by simp [boundaryScale]
  rw [e]
  refine hu.2.1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  rw [boundaryScale, ite_eq_right (ne_of_lt hγ)]

/-- A compactly supported `g` with values in `[0,1]`: `v g(v)` is bounded. -/
theorem bound_g {g : ℝ → ℝ} (hg1 : ∀ v, g v ∈ Icc (0 : ℝ) 1) (hc : HasCompactSupport g) : ∃ R : ℝ, ∀ v, 0 ≤ v → g v * v ≤ R := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, fun v hv => ?_⟩
  by_cases h : g v = 0
  · rw [h, zero_mul]; exact le_max_right _ _
  · have h1 : v ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g h)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg hv] at h1
    exact (mul_le_of_le_one_left hv (hg1 v).2).trans (h1.trans (le_max_left _ _))

/-- The disks of the common coupling converge: the field on each test and the area measure. -/
theorem state_tendsto {l : ℝ} (hl : 0 < l) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 2)) {ω : StripNoise}
    (hb : Tendsto (fun n => boundaryScale (u n)) atTop (𝓝 (boundaryScale 2))) (hb0 : 0 < boundaryScale 2)
    (H : Tendsto (fun n => P99.raw (u n) ω) atTop (𝓝 (P99.raw 2 ω)))
    (HV : Tendsto (fun n => (shapePerimeter (u n) ω).toReal) atTop (𝓝 (shapePerimeter 2 ω).toReal))
    (h0 : 0 < shapePerimeter 2 ω ∧ shapePerimeter 2 ω < ⊤) :
    (∀ ψ : Test quantumStrip, Tendsto (fun n => (S04.diskState (u n) (S04.diskField (u n) l ω)).1 ψ) atTop
      (𝓝 ((S04.diskState 2 (S04.diskField 2 l ω)).1 ψ))) ∧
    Tendsto (fun n => (S04.diskState (u n) (S04.diskField (u n) l ω)).2.1) atTop (𝓝 (S04.diskState 2 (S04.diskField 2 l ω)).2.1) := by
  have hV0 := ENNReal.toReal_pos h0.1.ne' h0.2.ne
  have hc : Tendsto (fun n => perimeterShift (u n) (l / boundaryScale (u n)) (shapePerimeter (u n) ω)) atTop
      (𝓝 (perimeterShift 2 (l / boundaryScale 2) (shapePerimeter 2 ω))) := by
    unfold perimeterShift
    exact (tendsto_const_nhds.div hu two_ne_zero).mul
      (((tendsto_const_nhds.div hb hb0.ne').div HV hV0.ne').log (div_pos (div_pos hl hb0) hV0).ne')
  constructor
  · intro ψ
    have h1 := (P99.tendsto_dist_iff quantumStrip).1 ((continuous_fst.tendsto _).comp H) ψ
    have h2 := h1.add (hc.mul_const (∫ z, ψ z))
    exact (P99.shift_apply (stripShape 2 ω) _ ψ).symm ▸ h2.congr fun n => (P99.shift_apply (stripShape (u n) ω) _ ψ).symm
  · have h1 : Tendsto (fun n => P99.areaOf (u n) (stripShape (u n) ω)) atTop (𝓝 (P99.areaOf 2 (stripShape 2 ω))) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp H
    have h2 := ((continuous_real_toNNReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (hu.mul hc))).smul h1
    rw [show (S04.diskState 2 (S04.diskField 2 l ω)).2.1 = _ from P99.areaOf_shift 2 (stripShape 2 ω) _]
    exact h2.congr fun n => (P99.areaOf_shift (u n) (stripShape (u n) ω) _).symm

section
attribute [local irreducible] S04.diskState S04.diskField shapeLaw

theorem measurable_sample (γ l : ℝ) : Measurable fun ω : StripNoise => S04.diskState γ (S04.diskField γ l ω) :=
  (P101.measurable_state γ).comp (measurable_const.prodMk measurable_id)

theorem disk_lint (γ l : ℝ) {G : DiskState → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ d, G d ∂diskLaw γ l = ∫⁻ ω, G (S04.diskState γ (S04.diskField γ l ω)) ∂shapeLaw γ := by
  unfold diskLaw
  exact lintegral_map hG (measurable_sample γ l)

attribute [local irreducible] diskLaw spunLaw S49.mass

theorem cyl_disk {n : ℕ} (φ : Fin n → Test pWin) {f : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ} (hC : S49.E1_chart) (hf : Continuous f)
    (hg : Continuous g) {γ l : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hl : 0 < l) :
    ∫⁻ h, ENNReal.ofReal (f (fun i => h (φ i)) * g (mass γ h).toReal) ∂spunLaw γ l = ∫⁻ d, mean φ f g γ d ∂diskLaw γ l := by
  have h1 : Measurable fun p : PField × ℝ => (fun i => p.1 (φ i) : Fin n → ℝ) :=
    measurable_pi_iff.2 fun i => (LQGMetric.measurable_distOn_apply (φ i)).comp measurable_fst
  have hF : Measurable fun p : PField × ℝ => ENNReal.ofReal (f (fun i => p.1 (φ i)) * g p.2) :=
    ((hf.measurable.comp h1).mul (hg.measurable.comp measurable_snd)).ennreal_ofReal
  have h2 := spun_mass hγ hl hC hF
  unfold mean inner obs area
  exact h2

attribute [local irreducible] mean

/-- The integral of `CylLimit` over the samples. -/
theorem cyl_sample {n : ℕ} {φ : Fin n → Test pWin} {f : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ} (hC : S49.E1_chart) (hf : Continuous f)
    (hg : Continuous g) (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ v, g v ∈ Icc (0 : ℝ) 1) {R : ℝ} (hR : ∀ v, 0 ≤ v → g v * v ≤ R)
    {γ l : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hl : 0 < l) :
    ∫⁻ h, ENNReal.ofReal (f (fun i => h (φ i)) * g (mass γ h).toReal) ∂spunLaw γ l =
      ENNReal.ofReal (∫ ω, (mean φ f g γ (S04.diskState γ (S04.diskField γ l ω))).toReal ∂shapeLaw γ) := by
  have hp := P101.shape_prob hγ
  have mM : Measurable (mean φ f g γ) := measurable_mean hf hg γ
  have hM : Measurable fun ω => mean φ f g γ (S04.diskState γ (S04.diskField γ l ω)) := mM.comp (measurable_sample γ l)
  have hle : ∀ ω, mean φ f g γ (S04.diskState γ (S04.diskField γ l ω)) ≤ ENNReal.ofReal R := fun ω => mean_le hf1 hg1 hR γ _
  have hfin : ∫⁻ ω, mean φ f g γ (S04.diskState γ (S04.diskField γ l ω)) ∂shapeLaw γ ≠ ⊤ :=
    ((lintegral_mono hle).trans_lt (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)).ne
  rw [cyl_disk φ hC hf hg hγ hl, disk_lint γ l mM, integral_toReal hM.aemeasurable (ae_of_all _ fun ω => (hle ω).trans_lt ENNReal.ofReal_lt_top),
    ENNReal.ofReal_toReal hfin]

end

theorem cyl_limit (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) (hu : U4_2_unit_limit) (hC : S49.E1_chart) {l : ℝ} (hl : 0 < l) :
    P604.CylLimit fun γ => spunLaw γ l := by
  intro n φ f g hf hf1 hg hg1 hc _
  obtain ⟨R, hR⟩ := bound_g hg1 hc
  have hR0 : 0 ≤ R := by simpa using hR 0 le_rfl
  refine P99.tendsto_of_sequences fun u hu2 hs => ?_
  obtain ⟨ms, hms, H⟩ := P99.good_sequence h2 hu2 hs
  refine ⟨ms, ?_⟩
  rw [cyl_sample hC hf hg hf1 hg1 hR (Or.inr rfl) hl,
    funext fun k => cyl_sample (φ := φ) hC hf hg hf1 hg1 hR (Or.inl (hs (ms k))) hl]
  refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
  have e2 : shapeLaw 2 = stripNoiseLaw := by simp [shapeLaw]
  have hin : ∀ᵐ ω ∂stripNoiseLaw, ∀ᵐ z ∂((S04.diskState 2 (S04.diskField 2 l ω)).2.1 : Measure ℂ), ‖z‖ < 1 := by
    have h := area_inside (γ := 2) (Or.inr rfl) hl
    rw [diskLaw, e2] at h
    exact ae_of_ae_map (measurable_sample 2 l).aemeasurable h
  rw [e2]
  have key := P99.tilt_limit (P99.tilt_of_vanishing h3) hms (fun k => hs (ms k))
    (F := fun k ω => (mean φ f g (u (ms k)) (S04.diskState (u (ms k)) (S04.diskField (u (ms k)) l ω))).toReal)
    (F₀ := fun ω => (mean φ f g 2 (S04.diskState 2 (S04.diskField 2 l ω))).toReal) (C := R)
    (fun k => ((measurable_mean hf hg _).comp (measurable_sample _ l)).ennreal_toReal.aestronglyMeasurable)
    (fun k ω => by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal hR0 (mean_le hf1 hg1 hR _ _))
    (by
      filter_upwards [H, hin, (h2.2.1 2 (Or.inr rfl)).2.2] with ω hω hi h0
      have hv := hms.mono_right nhdsWithin_le_nhds
      obtain ⟨a1, a2⟩ := state_tendsto hl hv ((scale_lim hu).comp hms) (P99.scale_pos h2 h3 (Or.inr rfl)) hω.1 hω.2 h0.2.2
      exact mean_tendsto hf hg hf1 hg1 hR hv a1 a2 hi)
  refine key.congr fun k => ?_
  rw [shapeLaw, ite_eq_right (hs (ms k)).2.ne]

/-- **`P604.Gap7`**, with no hypotheses. -/
theorem Gap7_of : CriticalFK.P604.Gap7 := fun h2 h3 hu hC hM _ hl => ⟨cyl_limit h2 h3 hu hC hl, area_law hl hC hM⟩

#print axioms Gap7_of
end CriticalFK.P850
