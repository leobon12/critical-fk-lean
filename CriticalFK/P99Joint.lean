import CriticalFK.P99Unit

/-! P99, L4.4 joint-law packet. The limit of the coupled states is identified through the weak limit at one fixed
perimeter, so that no property of the critical boundary measure is needed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

/-- The state of perimeter `ℓ` in raw units, with the boundary measure multiplied by `b`. -/
def st (γ ℓ b : ℝ) (ω : StripNoise) : DiskState :=
  (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω)),
    areaOf γ (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω))),
    b.toNNReal • lenOf γ (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω))))

theorem measurable_st (h' : U4_2_vanishing_tilt) {γ ℓ : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hℓ : 0 < ℓ) (b : ℝ) :
    Measurable (st γ ℓ b) := by
  have h1 := (h'.2.2.2 ℓ hℓ).1 γ hγ
  exact h1.fst.prodMk (h1.snd.fst.prodMk ((measurable_smul_measure b).comp h1.snd.snd))

theorem st_scale {γ : ℝ} (hb : 0 < boundaryScale γ) (s : ℝ) (ω : StripNoise) :
    diskState γ (S04.diskField γ s ω) = st γ (s / boundaryScale γ) (boundaryScale γ) ω := diskState_eq hb _

theorem scale_pos (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) :
    0 < boundaryScale γ := by
  rcases hγ with hγ | rfl
  · rw [boundaryScale, ite_eq_right hγ.2.ne]; exact (P90.scale_spec hγ).1
  · rw [scale_two]; exact (scale_critical h2 h3).1

/-- Convergence under the tilted laws along an almost surely convergent sequence. -/
theorem st_limit (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) {v ℓ b : ℕ → ℝ} {ℓ₀ b₀ : ℝ}
    (hv : Tendsto v atTop (𝓝[<] 2)) (hs : ∀ n, Subcritical (v n))
    (H : ∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun n => raw (v n) ω) atTop (𝓝 (raw 2 ω)) ∧
      Tendsto (fun n => (shapePerimeter (v n) ω).toReal) atTop (𝓝 (shapePerimeter 2 ω).toReal))
    (hℓ : ∀ n, 0 < ℓ n) (hb : ∀ n, 0 < b n) (hℓ0 : 0 < ℓ₀) (h1 : Tendsto ℓ atTop (𝓝 ℓ₀)) (h4 : Tendsto b atTop (𝓝 b₀))
    (g : BoundedContinuousFunction DiskState ℝ) :
    Tendsto (fun n => ∫ ω, g (st (v n) (ℓ n) (b n) ω) ∂diskTilt (v n)) atTop
      (𝓝 (∫ ω, g (rescale 2 ℓ₀ b₀ (shapePerimeter 2 ω).toReal (raw 2 ω)) ∂stripNoiseLaw)) := by
  refine tilt_limit (tilt_of_vanishing h3) hv hs (F := fun n ω => g (st (v n) (ℓ n) (b n) ω)) (C := ‖g‖)
    (fun n => ((measurable_state g.continuous).comp
      (measurable_st h3 (Or.inl (hs n)) (hℓ n) (b n))).aestronglyMeasurable)
    (fun n ω => g.norm_coe_le_norm _) ?_
  have hf : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, 0 < shapePerimeter (v n) ω ∧ shapePerimeter (v n) ω < ⊤ :=
    ae_all_iff.2 fun n => (h2.2.1 _ (Or.inl (hs n))).2.2.mono fun ω h => h.2.2
  filter_upwards [H, hf, (h2.2.1 2 (Or.inr rfl)).2.2] with ω H hf h0
  refine (g.continuous.tendsto _).comp ?_
  refine (tendsto_rescale (hv.mono_right nhdsWithin_le_nhds) h1 h4 H.2 H.1 two_ne_zero hℓ0
    (ENNReal.toReal_pos h0.2.2.1.ne' h0.2.2.2.ne)).congr fun n => ?_
  exact (state_eq (sub_mem (hs n)).1 (hs n).2.ne (hℓ n) (hb n) (hf n)).symm

/-- Multiplication of the boundary measure. -/
def unitsFun (b : ℝ) (x : DiskState) : DiskState := (x.1, x.2.1, b.toNNReal • x.2.2)

theorem continuous_unitsFun (b : ℝ) : Continuous (unitsFun b) := by
  have h : Continuous fun x : DiskState => b.toNNReal • x.2.2 := (continuous_const (y := b.toNNReal)).smul continuous_snd.snd
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk h)

def units (b : ℝ) : C(DiskState, DiskState) := ⟨unitsFun b, continuous_unitsFun b⟩

theorem units_rescale (γ ℓ V : ℝ) {b : ℝ} (hb : 0 < b) (x : DiskState) :
    units b (rescale γ ℓ 1 V x) = rescale γ ℓ b V x := by
  have e : b.toNNReal • (1 * (ℓ / V)).toNNReal • x.2.2 = (b * (ℓ / V)).toNNReal • x.2.2 := by
    rw [smul_smul, ← Real.toNNReal_mul hb.le, one_mul]
  exact Prod.ext rfl (Prod.ext rfl e)

theorem units_st (γ ℓ b : ℝ) (ω : StripNoise) : units b (st γ ℓ 1 ω) = st γ ℓ b ω := by
  have e : b.toNNReal • (1 : ℝ).toNNReal • lenOf γ (st γ ℓ 1 ω).1 = b.toNNReal • lenOf γ (st γ ℓ 1 ω).1 := by
    rw [Real.toNNReal_one, one_smul]
  exact Prod.ext rfl (Prod.ext rfl e)

theorem st_one (γ ℓ : ℝ) (ω : StripNoise) : st γ ℓ 1 ω =
    (let h := shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω));
      (h, finiteVersion ((S04.stripArea γ h).map compactify), finiteVersion ((stripLengthInitial γ h).map compactify))) := by
  have e : (1 : ℝ).toNNReal • lenOf γ (st γ ℓ 1 ω).1 = lenOf γ (st γ ℓ 1 ω).1 := by
    rw [Real.toNNReal_one, one_smul]
  exact Prod.ext rfl (Prod.ext rfl e)

theorem integral_disk {γ s : ℝ} (hD : Measurable (fun ω => diskState γ (S04.diskField γ s ω)))
    (f : BoundedContinuousFunction DiskState ℝ) :
    ∫ x, f x ∂diskLaw γ s = ∫ ω, f (diskState γ (S04.diskField γ s ω)) ∂shapeLaw γ :=
  integral_map hD.aemeasurable (measurable_state f.continuous).aestronglyMeasurable

/-- A sequence of parameters with almost sure convergence of the raw states. -/
theorem good_sequence (h2 : U4_2_untilted_limit) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[<] 2)) (hsub : ∀ n, Subcritical (u n)) :
    ∃ ms : ℕ → ℕ, Tendsto (fun n => u (ms n)) atTop (𝓝[<] 2) ∧ ∀ᵐ ω ∂stripNoiseLaw,
      Tendsto (fun n => raw (u (ms n)) ω) atTop (𝓝 (raw 2 ω)) ∧
      Tendsto (fun n => (shapePerimeter (u (ms n)) ω).toReal) atTop (𝓝 (shapePerimeter 2 ω).toReal) := by
  obtain ⟨ms, hms, H⟩ := subsequence h2 hu hsub
  exact ⟨ms, hu.comp hms.tendsto_atTop, H.mono fun ω h => ⟨h.1, h.2.2⟩⟩

theorem exists_sequence (h2 : U4_2_untilted_limit) : ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝[<] 2) ∧ (∀ n, Subcritical (v n)) ∧
    ∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun n => raw (v n) ω) atTop (𝓝 (raw 2 ω)) ∧
      Tendsto (fun n => (shapePerimeter (v n) ω).toReal) atTop (𝓝 (shapePerimeter 2 ω).toReal) := by
  obtain ⟨v, hv⟩ := exists_seq_tendsto (𝓝[<] (2:ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually sub_near)
  have hsub : ∀ n, Subcritical (v (n + N)) := fun n => hN _ (Nat.le_add_left _ _)
  obtain ⟨ms, h1, h2⟩ := good_sequence h2 (hv.comp (tendsto_add_atTop_nat N)) hsub
  exact ⟨fun n => v (ms n + N), h1, fun n => hsub _, h2⟩

/-- **Identification of the limit**: the rescaled critical raw state has the same mean as the critical disk. -/
theorem ident (h2 : U4_2_untilted_limit) (h3 : U4_2_vanishing_tilt) {s : ℝ} (hs : 0 < s)
    (f : BoundedContinuousFunction DiskState ℝ) :
    ∫ ω, f (rescale 2 (s / boundaryScale 2) (boundaryScale 2) (shapePerimeter 2 ω).toReal (raw 2 ω)) ∂stripNoiseLaw =
      ∫ ω, f (diskState 2 (S04.diskField 2 s ω)) ∂stripNoiseLaw := by
  have hb0 := scale_pos h2 h3 (Or.inr rfl)
  have hℓ0 : 0 < s / boundaryScale 2 := div_pos hs hb0
  obtain ⟨v, hv, hsub, H⟩ := exists_sequence h2
  let g := f.compContinuous (units (boundaryScale 2))
  have M1 := st_limit h2 h3 hv hsub H (ℓ := fun _ => s / boundaryScale 2) (b := fun _ => 1) (fun _ => hℓ0) (fun _ => one_pos) hℓ0
    tendsto_const_nhds tendsto_const_nhds g
  obtain ⟨m1, w1⟩ := h3.2.2.2 (s / boundaryScale 2) hℓ0
  have M2 := (w1 g).comp hv
  have ob : ∀ γ : ℝ, Subcritical γ ∨ γ = 2 → ∀ Q : Measure StripNoise,
      ∫ x, g x ∂Q.map (st γ (s / boundaryScale 2) 1) = ∫ ω, g (st γ (s / boundaryScale 2) 1 ω) ∂Q := fun γ hγ Q =>
    integral_map (measurable_st h3 hγ hℓ0 1).aemeasurable (measurable_state g.continuous).aestronglyMeasurable
  have so : ∀ γ, st γ (s / boundaryScale 2) 1 = _ := fun γ => funext fun ω => st_one γ (s / boundaryScale 2) ω
  have M3 : Tendsto (fun n => ∫ ω, g (st (v n) (s / boundaryScale 2) 1 ω) ∂diskTilt (v n)) atTop
      (𝓝 (∫ ω, g (st 2 (s / boundaryScale 2) 1 ω) ∂stripNoiseLaw)) := by
    rw [← ob 2 (Or.inr rfl), so]
    refine M2.congr fun n => ?_
    rw [← ob _ (Or.inl (hsub n)), so]
    show ∫ x, g x ∂(shapeLaw (v n)).map _ = _
    rw [shapeLaw, ite_eq_right (hsub n).2.ne]
  have e := tendsto_nhds_unique M1 M3
  refine Eq.trans ?_ (e.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show f _ = f (units (boundaryScale 2) _)
    rw [units_rescale _ _ _ hb0]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show f (units (boundaryScale 2) _) = f _
    rw [units_st, st_scale hb0]

/-- **L4.4, joint law.** -/
theorem L4_4_joint_of (h2 : CriticalFK.S04.U4_2_untilted_limit) (h3 : CriticalFK.S04.U4_2_vanishing_tilt) :
    CriticalFK.S04.L4_4_joint := by
  intro s hs
  have hD : ∀ γ : ℝ, Subcritical γ ∨ γ = 2 → Measurable (fun ω => diskState γ (S04.diskField γ s ω)) := fun γ hγ =>
    measurable_diskState h3 hγ (scale_pos h2 h3 hγ) hs
  refine ⟨fun γ hγ => ⟨hD γ hγ, ?_⟩, fun f => ?_⟩
  · refine (Measure.isProbabilityMeasure_map_iff (hD γ hγ).aemeasurable).2 ?_
    rcases hγ with hγ | rfl
    · rw [shapeLaw, ite_eq_right hγ.2.ne]; exact P90.tilt_probability (sub_mem hγ)
    · rw [shapeLaw, ite_eq_left rfl]; infer_instance
  have hb0 := scale_pos h2 h3 (Or.inr rfl)
  have Hb : Tendsto boundaryScaleBelow (𝓝[<] (2:ℝ)) (𝓝 (boundaryScale 2)) := scale_two ▸ (scale_critical h2 h3).2
  refine tendsto_of_sequences fun u hu hsub => ?_
  obtain ⟨ms, hv, H⟩ := good_sequence h2 hu hsub
  have hbn : ∀ n, 0 < boundaryScaleBelow (u (ms n)) := fun n => (P90.scale_spec (hsub (ms n))).1
  refine ⟨ms, ?_⟩
  have L := st_limit h2 h3 hv (fun n => hsub _) H (fun n => div_pos hs (hbn n)) hbn (div_pos hs hb0)
    (tendsto_const_nhds.div (Hb.comp hv) hb0.ne') (Hb.comp hv) f
  rw [ident h2 h3 hs f] at L
  rw [S04.criticalDisk, integral_disk (hD 2 (Or.inr rfl)), shapeLaw, ite_eq_left rfl]
  refine L.congr fun n => ?_
  have hn := hsub (ms n)
  have hbe : boundaryScale (u (ms n)) = boundaryScaleBelow (u (ms n)) := by
    rw [boundaryScale, ite_eq_right hn.2.ne]
  rw [integral_disk (hD _ (Or.inl hn)), shapeLaw, ite_eq_right hn.2.ne]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show f _ = f _
  rw [st_scale (scale_pos h2 h3 (Or.inl hn)), hbe]

end CriticalFK.P99
