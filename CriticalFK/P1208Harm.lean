import CriticalFK.P1208Rec

/-! P1208: the mean of the record is harmonic in the window. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {K : Ω → PlaneField} {G : Set Ω} {W : Ω → Window}

omit mΩ in
/-- A variable with the characters of zero on a set vanishes there. -/
theorem zero_of_chars [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {S : Set Ω}
    (h : ∀ a : ℝ, ∫ ω in S, cis (a * X ω) ∂P = ∫ _ in S, (1 : ℂ) ∂P) :
    ∀ᵐ ω ∂P.restrict S, X ω = 0 := by
  have e : (P.restrict S).map X = (P.restrict S).map fun _ => (0 : ℝ) := by
    refine Measure.ext_of_charFun (funext fun a => ?_)
    rw [charFun_apply_real, charFun_apply_real, integral_map hX.aemeasurable (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) ((h a).trans
      (integral_congr_ae (ae_of_all _ fun ω => ?_)))
    · show _ = cis _
      unfold cis; push_cast; rfl
    · simp
  have h1 : (P.restrict S).map X {0}ᶜ = 0 := by
    rw [e, Measure.map_apply measurable_const (measurableSet_singleton _).compl]; simp
  rw [Measure.map_apply hX (measurableSet_singleton _).compl] at h1
  exact h1

theorem lap_dir (k : ℕ) : lap (dir k) = N37_4Fin.lapT ⊤ (N37_4Fin.lgen ⊤ (ix k)) :=
  DFunLike.ext' (lap_zsT _)

theorem fac_zero (θ : Dir) (a : ℝ) :
    fac θ a 0 = ((Real.exp (-(a ^ 2 * ‖gd θ‖ ^ 2 / 2)) : ℝ) : ℂ) := by
  have : ∫ z, (0 : PlaneTest) z * θ.1 z = 0 := by simp
  rw [fac, this, mul_zero, sub_zero, norm_gd_sq]

theorem FreshOn.harmonic [IsProbabilityMeasure P] (F : FreshOn 𝒥 P K G W) {g : Ω → PlaneField}
    (hg : Measurable g)
    (hc : ∀ E, MeasurableSet[recd 𝒥 K W] E → E ⊆ G → ∀ (φ : PlaneTest) (a : ℝ),
        ∫ ω in E, cis (a * K ω φ) ∂P =
          ∫ ω in E, charGaussian (a * g ω φ) (a ^ 2 * greenCov (points (W ω)) φ φ) ∂P) :
    ∀ᵐ ω ∂P, ω ∈ G → HarmonicDist (g ω) (points (W ω)) := by
  have key : ∀ k, ∀ᵐ ω ∂P, ω ∈ G → tsupport (dir k).1 ⊆ points (W ω) → g ω (lap (dir k)) = 0 :=
    fun k => by
    let S : Set Ω := G ∩ W ⁻¹' {V | tsupport (dir k).1 ⊆ points V}
    have hS𝒥 : MeasurableSet[𝒥] S := F.hG.inter (F.hW (meas_supp k))
    have hS := F.le _ hS𝒥
    have h0 := zero_of_chars (P := P) (X := fun ω => g ω (lap (dir k))) (S := S)
      ((measurable_distOn_apply _).comp hg) fun a => by
      have h1 := F.fresh (dir k) S hS𝒥 inter_subset_left (fun ω h => h.2) a 0
      have e1 : ∀ φ : PlaneTest, ∫ ω, S.indicator (fun _ => (1 : ℂ)) ω * cis (K ω φ) ∂P =
          ∫ ω in S, cis (K ω φ) ∂P := fun φ => by
        rw [← integral_indicator hS]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        by_cases hω : ω ∈ S <;> simp [hω]
      rw [e1, e1, zero_add] at h1
      have h2 := hc S ((le_sup_left : 𝒥 ≤ recd 𝒥 K W) _ hS𝒥) inter_subset_left (lap (dir k)) a
      have e2 : ∫ ω in S, cis (K ω (a • lap (dir k))) ∂P =
          ∫ ω in S, cis (a * K ω (lap (dir k))) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω => by
          show cis _ = cis _
          rw [map_smul, smul_eq_mul])
      have e3 : ∫ ω in S, charGaussian (a * g ω (lap (dir k)))
          (a ^ 2 * greenCov (points (W ω)) (lap (dir k)) (lap (dir k))) ∂P =
          fac (dir k) a 0 * ∫ ω in S, cis (a * g ω (lap (dir k))) ∂P := by
        rw [← integral_const_mul]
        refine setIntegral_congr_ae hS ?_
        filter_upwards [F.adm] with ω hω hS'
        have hA := hω hS'.1
        have r1 : rv (W ω) (lap (dir k)) = gd (dir k) := rv_lap hA
          (⟨(dir k).1, (dir k).2.1, (dir k).2.2.1, hS'.2⟩ : zsSub ((W ω : Window) : Set ℂ))
        have r2 : ‖rv (W ω) (lap (dir k))‖ ^ 2 =
          greenCov (points (W ω)) (lap (dir k)) (lap (dir k)) := norm_rv_sq hA _
        rw [← r2, r1, fac_zero]
        unfold charGaussian cis
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hne : fac (dir k) a 0 ≠ 0 := by
        rw [fac_zero]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
      rw [← e2, h1, e3] at h2
      rw [← mul_left_cancel₀ hne h2]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show cis (K ω 0) = 1
      rw [_root_.map_zero]; simp [cis]
    filter_upwards [(ae_restrict_iff' hS).1 h0] with ω h h1 h2
    exact h ⟨h1, h2⟩
  filter_upwards [ae_all_iff.2 key] with ω h hG
  refine N37_4Fin.harmonic_of_gen le_top (g ω) fun q hq => ?_
  obtain ⟨k, rfl⟩ := ix_surj q
  rw [← lap_dir]
  exact h k hG hq

end CriticalFK.P1208
