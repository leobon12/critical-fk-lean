import CriticalFK.P99Critical

/-! P98, U4.2-vanishing-tilt: the perimeter tilt disappears, and the shifted states of positive initial perimeter
converge in law. Only the untilted limit is used. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P98
open CriticalFK.S04 CriticalFK.P99

theorem exponent_tendsto : Tendsto exponent (𝓝[<] (2:ℝ)) (𝓝 0) := by
  have h : ContinuousAt exponent 2 := by
    unfold exponent drift Q QuantumZipper.Qc
    fun_prop (disch := norm_num)
  have e : exponent 2 = 0 := by unfold exponent drift Q QuantumZipper.Qc; norm_num
  exact e ▸ h.tendsto.mono_left nhdsWithin_le_nhds

theorem measurable_shapePerimeter (h : U4_2_untilted_limit) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) :
    Measurable (shapePerimeter γ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (h.2.1 γ hγ).2.1

/-- The two forms of the vanishing of the tilt. -/
theorem tilt_vanishes (h : U4_2_untilted_limit) :
    Tendsto (fun γ => ∫ ω, |(perimeterPower γ ω).toReal - 1| ∂stripNoiseLaw) (𝓝[<] (2:ℝ)) (𝓝 0) ∧
    Tendsto (fun γ => ∫ ω, |(perimeterPower γ ω / perimeterMoment γ).toReal - 1| ∂stripNoiseLaw)
      (𝓝[<] (2:ℝ)) (𝓝 0) := by
  obtain ⟨q, γ₀, hq, h0, C, hC, hM, -⟩ := h.2.2.2.2.2.2.1
  have hP : IsProbabilityMeasure stripNoiseLaw := by unfold stripNoiseLaw; infer_instance
  refine VanishingPowerGeneral_of StripNoise _ stripNoiseLaw hP initialPerimeter (shapePerimeter 2) exponent
    P90.measurable_perimeter (measurable_shapePerimeter h (Or.inr rfl))
    ((h.2.1 2 (Or.inr rfl)).2.2.mono fun ω H => H.2.2) (fun ε hε => ?_) ?_ exponent_tendsto ⟨q, hq, C, hC, ?_⟩
  · refine (h.2.2.2.2.2.1 ε hε).congr' ?_
    filter_upwards [sub_near] with γ hγ
    rw [P99.perimeter_eq hγ]
  · filter_upwards [sub_near] with γ hγ
    refine ⟨(P90.exponent_pos (P99.sub_mem hγ)).le, ?_⟩
    rw [← P99.perimeter_eq hγ]
    exact (h.2.1 γ (Or.inl hγ)).2.2.mono fun ω H => H.2.2
  · filter_upwards [sub_near, Ioo_mem_nhdsLT h0.2] with γ hγ hI
    refine le_trans (lintegral_mono fun ω => ?_) (hM γ ⟨hI.1, hI.2.le⟩)
    rw [← P99.perimeter_eq hγ]
    exact le_add_self

theorem lenOf_shift_all (γ : ℝ) (h : StripField) (c : ℝ) :
    lenOf γ (shift h c) = (Real.exp (γ / 2 * c)).toNNReal • lenOf γ h := by
  by_cases h2 : γ = 2
  · subst h2; exact lenOf_shift_two h c
  · exact lenOf_shift h2 h c

theorem measurable_smul_finite {Ω : Type} [MeasurableSpace Ω] {k : Ω → ℝ≥0} {m : Ω → FiniteMeasure ℂ}
    (hk : Measurable k) (hm : Measurable m) : Measurable fun ω => k ω • m ω := by
  suffices H : Measurable fun ω => ((k ω • m ω : FiniteMeasure ℂ) : Measure ℂ) from
    H.subtype_mk (h := fun ω => (k ω • m ω).2)
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun ω => ((k ω • m ω : FiniteMeasure ℂ) : Measure ℂ) B) = fun ω => (k ω : ℝ≥0∞) * (m ω : Measure ℂ) B := by
    funext ω
    rw [FiniteMeasure.toMeasure_smul]; rfl
  rw [e]
  exact hk.coe_nnreal_ennreal.mul ((Measure.measurable_coe hB).comp (measurable_subtype_coe.comp hm))

theorem measurable_state_raw (h : U4_2_untilted_limit) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) (ℓ : ℝ) :
    Measurable (st γ ℓ 1) := by
  have hc : Measurable fun ω => perimeterShift γ ℓ (shapePerimeter γ ω) := by
    unfold perimeterShift
    exact (Real.measurable_log.comp (measurable_const.div (measurable_shapePerimeter h hγ).ennreal_toReal)).const_mul _
  have hs : Measurable fun ω => shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω)) := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [P99.shift_apply]
    exact ((LQGMetric.measurable_distOn_apply φ).comp (P90.measurable_stripShape γ)).add (hc.mul_const _)
  have hk : ∀ a : ℝ, Measurable fun ω => (Real.exp (a * perimeterShift γ ℓ (shapePerimeter γ ω))).toNNReal := fun a =>
    (Real.measurable_exp.comp (hc.const_mul a)).real_toNNReal
  have ha : Measurable fun ω => areaOf γ (stripShape γ ω) := P91.measurable_finiteVersion.comp
    ((Measure.measurable_map _ P99.measurable_compactify).comp (h.2.1 γ hγ).1)
  have hb : Measurable fun ω => lenOf γ (stripShape γ ω) := P91.measurable_finiteVersion.comp
    ((Measure.measurable_map _ P99.measurable_compactify).comp (h.2.1 γ hγ).2.1)
  have e : st γ ℓ 1 = fun ω => (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω)),
      (Real.exp (γ * perimeterShift γ ℓ (shapePerimeter γ ω))).toNNReal • areaOf γ (stripShape γ ω),
      (Real.exp (γ / 2 * perimeterShift γ ℓ (shapePerimeter γ ω))).toNNReal • lenOf γ (stripShape γ ω)) := by
    funext ω
    rw [st, areaOf_shift, lenOf_shift_all, Real.toNNReal_one, one_smul]
  rw [e]
  exact hs.prodMk ((measurable_smul_finite (hk _) ha).prodMk (measurable_smul_finite (hk _) hb))

theorem state_law (h : U4_2_untilted_limit) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    WeakLaw (𝓝[<] (2:ℝ)) (fun γ => (shapeLaw γ).map (st γ ℓ 1)) (stripNoiseLaw.map (st 2 ℓ 1)) := by
  intro f
  have ob : ∀ γ : ℝ, Subcritical γ ∨ γ = 2 → ∀ Q : Measure StripNoise,
      ∫ x, f x ∂(Q.map (st γ ℓ 1)) = ∫ ω, f (st γ ℓ 1 ω) ∂Q := fun γ hγ Q =>
    integral_map (measurable_state_raw h hγ ℓ).aemeasurable (measurable_state f.continuous).aestronglyMeasurable
  refine tendsto_of_sequences fun u hu hsub => ?_
  obtain ⟨ms, hv, H⟩ := good_sequence h hu hsub
  refine ⟨ms, ?_⟩
  have T := st_tendsto h hv (fun n => hsub _) H (ℓ := fun _ => ℓ) (b := fun _ => 1) (fun _ => hℓ) (fun _ => one_pos) hℓ
    tendsto_const_nhds tendsto_const_nhds
  have L := tilt_limit (tilt_vanishes h).2 hv (fun n => hsub _) (F := fun n ω => f (st (u (ms n)) ℓ 1 ω)) (C := ‖f‖)
    (fun n => ((measurable_state f.continuous).comp
      (measurable_state_raw h (Or.inl (hsub _)) ℓ)).aestronglyMeasurable)
    (fun n ω => f.norm_coe_le_norm _) (F₀ := fun ω => f (st 2 ℓ 1 ω)) ?_
  · rw [ob 2 (Or.inr rfl)]
    refine L.congr fun n => ?_
    rw [ob _ (Or.inl (hsub _)), shapeLaw, ite_eq_right (hsub _).2.ne]
  · filter_upwards [T, (h.2.1 2 (Or.inr rfl)).2.2] with ω h1 h2
    rw [st_two hℓ one_pos h2.2.2]
    exact (f.continuous.tendsto _).comp h1

/-- **U4.2-vanishing-tilt.** -/
theorem U4_2_vanishing_tilt_of (h : CriticalFK.S04.U4_2_untilted_limit) : CriticalFK.S04.U4_2_vanishing_tilt := by
  refine ⟨VanishingPowerGeneral_of, (tilt_vanishes h).1, (tilt_vanishes h).2, fun ℓ hℓ => ?_⟩
  have so : ∀ γ, st γ ℓ 1 = _ := fun γ => funext fun ω => st_one γ ℓ ω
  have h1 := state_law h hℓ
  have h2 := fun γ hγ => measurable_state_raw h (γ := γ) hγ ℓ
  simp only [so] at h1 h2
  exact ⟨h2, h1⟩

end CriticalFK.P98
