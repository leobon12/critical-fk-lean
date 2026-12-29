import CriticalFK.P35Exact
import CriticalFK.P35Glue
import CriticalFK.P35Markov
import CriticalFK.P50PathLocal

/-! P35: null sets of the path with Lebesgue height and Lebesgue position of its maximum, read in the window `[-T,T]`:
Brownian motion from a Lebesgue point which stays below `B` in the window, and two independent tails below `B`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.S24N8A MoT.Pf.S24_N7

/-- `N` is a null set for the paths whose maximum is below `B`. -/
def NullB (B : ℝ) (N : Set C(ℝ, ℝ)) : Prop :=
  ∀ᵐ m : ℝ, m < B → ∀ᵐ s : ℝ, ∀ᵐ b ∂twoSided, shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m) ∉ N

theorem measurable_shiftR (s : ℝ) : Measurable (shiftC s) :=
  measurable_shift2.comp (measurable_id.prodMk measurable_const)

theorem measurable_smulC (c : ℝ) : Measurable fun X : C(ℝ, ℝ) => c • X :=
  ContinuousMap.measurable_iff_eval.2 fun t => (continuous_eval_const t).measurable.const_mul c

theorem ae_not_mem_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β} (hf : Measurable f)
    {N : Set β} (hN : MeasurableSet N) : μ.map f N = 0 ↔ ∀ᵐ a ∂μ, f a ∉ N := by
  rw [Measure.map_apply hf hN, ae_iff]
  simp only [not_not]
  rfl

theorem null_base (B : ℝ) (T : ℝ≥0) {N : Set C(ℝ, ℝ)} (hN : MeasurableSet N) :
    NullB B N ↔ ∀ᵐ r : ℝ, 0 < r → ∀ᵐ z ∂V3.prod V3,
      shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2)) ∉ N := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : √2 ≠ 0 := h2.ne'
  set f : C(ℝ, ℝ) → C(ℝ, ℝ) := fun X => shiftC T ((√2)⁻¹ • X) with hf
  have mf : Measurable f := (measurable_shiftR T).comp (measurable_smulC _)
  have hN2 : MeasurableSet (f ⁻¹' N) := mf hN
  have L : peakM (√2 * B) (f ⁻¹' N) = 0 ↔ NullB B N := by
    have mp := measurable_peakArg 0
    rw [peakM, ae_not_mem_map mp hN2]
    rw [Measure.ae_prod_iff_ae_ae (p := fun q : (ℝ × ℝ) × TwoSided => shiftC q.1.2 (pth 0 (q.2, q.1.1)) ∉ f ⁻¹' N)
      (mp hN2.compl)]
    have mq : MeasurableSet {p : ℝ × ℝ | ∀ᵐ b ∂twoSided, shiftC p.2 (pth 0 (b, p.1)) ∉ f ⁻¹' N} := by
      have h := measurable_measure_prodMk_left (ν := twoSided) (mp hN2)
      have e : {p : ℝ × ℝ | ∀ᵐ b ∂twoSided, shiftC p.2 (pth 0 (b, p.1)) ∉ f ⁻¹' N} =
          (fun x => twoSided (Prod.mk x ⁻¹' ((fun q : (ℝ × ℝ) × TwoSided => shiftC q.1.2 (pth 0 (q.2, q.1.1))) ⁻¹' (f ⁻¹' N)))) ⁻¹' {0} := by
        ext x
        change (∀ᵐ b ∂twoSided, _) ↔ twoSided _ = 0
        rw [ae_iff]
        simp only [not_not]
        rfl
      rw [e]; exact h (measurableSet_singleton 0)
    rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => ∀ᵐ b ∂twoSided, shiftC p.2 (pth 0 (b, p.1)) ∉ f ⁻¹' N) mq,
      ae_restrict_iff' measurableSet_Iio, ← ae_affine h2' 0]
    refine eventually_congr (ae_of_all _ fun m => ?_)
    have c1 : 0 + m * √2 ∈ Iio (√2 * B) ↔ m < B := by
      rw [mem_Iio, zero_add, mul_comm m]; exact mul_lt_mul_iff_right₀ h2
    rw [c1]
    refine imp_congr_right fun _ => ?_
    rw [← ae_affine (p := fun s => ∀ᵐ b ∂twoSided, shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m) ∉ N) one_ne_zero (T : ℝ)]
    refine eventually_congr (ae_of_all _ fun s => eventually_congr (ae_of_all _ fun b => ?_))
    have e : f (shiftC s (pth 0 (b, 0 + m * √2))) = shiftC (T + s * 1) (P50.shapePath 0 b + ContinuousMap.const ℝ m) := by
      ext t
      change (√2)⁻¹ * pth 0 (b, 0 + m * √2) (t + T + s) = (√2)⁻¹ * pth (√2 * 0) (b, 0) (t + (T + s * 1)) + m
      rw [mul_zero, pth_apply, pth_apply, show t + (T + s * 1) = t + T + s by ring]
      field_simp; ring
    change f _ ∉ N ↔ _
    rw [e]
  have R : baseM (√2 * B) (f ⁻¹' N) = 0 ↔ ∀ᵐ r : ℝ, 0 < r → ∀ᵐ z ∂V3.prod V3,
      shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2)) ∉ N := by
    have mD : Measurable fun q => depth (√2 * B) (basePair q) := (measurable_depth _).comp measurable_basePair
    have hw : Measurable fun y : ℝ => ENNReal.ofReal y * ENNReal.ofReal y :=
      ENNReal.measurable_ofReal.mul ENNReal.measurable_ofReal
    rw [baseM, ae_not_mem_map mD hN2,
      Measure.ae_prod_iff_ae_ae (p := fun q => depth (√2 * B) (basePair q) ∉ f ⁻¹' N) (mD hN2.compl),
      ae_withDensity_iff hw, ae_restrict_iff' measurableSet_Ioi, ← ae_affine h2' 0]
    refine eventually_congr (ae_of_all _ fun r => ?_)
    have c1 : 0 + r * √2 ∈ Ioi (0 : ℝ) ↔ 0 < r := by
      rw [mem_Ioi, zero_add]; exact mul_pos_iff_of_pos_right h2
    rw [c1]
    refine imp_congr_right fun hr => ?_
    have c2 : ENNReal.ofReal (0 + r * √2) * ENNReal.ofReal (0 + r * √2) ≠ 0 := by
      have := (ENNReal.ofReal_pos.2 (c1.2 hr)).ne'
      exact mul_ne_zero this this
    rw [imp_iff_right c2]
    refine eventually_congr (ae_of_all _ fun z => ?_)
    have e : f (depth (√2 * B) (basePair (0 + r * √2, z))) = shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2)) := by
      have hr' : (0 + r * √2) / √2 = r := by rw [zero_add, mul_div_cancel_right₀ _ h2']
      ext t
      change (√2)⁻¹ * depth (√2 * B) (√2 • fullPath (axis ((0 + r * √2) / √2)) z.1, √2 • fullPath (axis ((0 + r * √2) / √2)) z.2) (t + T) = _
      rw [hr']
      change (√2)⁻¹ * (√2 * B - (√2 * _ + √2 * _ - √2 * _)) = B - (_ + _ - _)
      field_simp
    change f _ ∉ N ↔ _
    rw [e]
  rw [← L, peakM_eq, R]

/-- **The window description.** -/
theorem null_window (B : ℝ) (T : ℝ≥0) {N : Set C(ℝ, ℝ)} (hN : MeasurableSet N) :
    NullB B N ↔ ∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener,
      x < B → (∀ t ≤ 2 * T, up x w t ≤ B) → up x w (2 * T) < B → up x w ∈ Good B T N := by
  rw [null_base B T hN, ← ae_affine (p := fun x => ∀ᵐ w ∂MoT.wiener,
      x < B → (∀ t ≤ 2 * T, up x w t ≤ B) → up x w (2 * T) < B → up x w ∈ Good B T N) (neg_ne_zero.2 one_ne_zero) B]
  refine eventually_congr (ae_of_all _ fun r => ?_)
  by_cases hr : 0 < r
  swap
  · refine ⟨fun _ => ae_of_all _ fun w h => absurd h (by push Not; linarith), fun _ h => absurd h hr⟩
  rw [imp_iff_right hr]
  have hx : B + r * -1 = B - r := by ring
  rw [hx]
  have hv := axis_ne hr
  have hn := nrm_axis hr.le
  -- the integrand
  let J : HalfPath × HalfPath × HalfPath → ℝ≥0∞ := fun p => (glue T ⁻¹' N).indicator 1 (refl B p.1, refl B p.2.1, refl B p.2.2)
  have mJ : Measurable J := (measurable_one.indicator (measurable_glue T hN)).comp
    (((measurable_refl B).comp measurable_fst).prodMk (((measurable_refl B).comp measurable_snd.fst).prodMk
      ((measurable_refl B).comp measurable_snd.snd)))
  let Ψ : HalfPath × HalfPath → ℝ≥0∞ := fun p => ∫⁻ w', J (fullPath (axis r) w', p.1, p.2) ∂V3
  have mF := measurable_fullPath (axis r)
  have mJ2 : Measurable fun q : (HalfPath × HalfPath) × (Fin 3 → HalfPath) => J (fullPath (axis r) q.2, q.1.1, q.1.2) := by
    have g1 : Measurable fun q : (HalfPath × HalfPath) × (Fin 3 → HalfPath) => q.2 := measurable_snd
    have g2 : Measurable fun q : (HalfPath × HalfPath) × (Fin 3 → HalfPath) => q.1 := measurable_fst
    have g3 := mJ.comp ((mF.comp g1).prodMk (g2.fst.prodMk g2.snd))
    exact g3
  have mΨ : Measurable Ψ := by
    have g := mJ2.lintegral_prod_right' (ν := V3)
    exact g
  have f1 : Measurable fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => q.1 := measurable_fst
  have f2 : Measurable fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => q.2 := measurable_snd
  have hM := fullPath_markov hv (2 * T) mΨ
  rw [hn] at hM
  have J0 (a b c : HalfPath) : J (a, b, c) = 0 ↔ glue T (refl B a, refl B b, refl B c) ∉ N := by
    change (glue T ⁻¹' N).indicator 1 _ = 0 ↔ _
    rw [indicator_apply_eq_zero]
    exact ⟨fun h h' => one_ne_zero (h h'), fun h h' => absurd h' h⟩
  have Jstop (a b c : HalfPath) : J (a, stopPath (2 * T) b, c) = J (a, b, c) := by
    have e : refl B (stopPath (2 * T) b) = stopPath (2 * T) (refl B b) := rfl
    change (glue T ⁻¹' N).indicator (1 : HalfPath × HalfPath × HalfPath → ℝ≥0∞) _ =
      (glue T ⁻¹' N).indicator (1 : HalfPath × HalfPath × HalfPath → ℝ≥0∞) _
    have key : (refl B a, refl B (stopPath (2 * T) b), refl B c) ∈ glue T ⁻¹' N ↔ (refl B a, refl B b, refl B c) ∈ glue T ⁻¹' N := by
      rw [mem_preimage, mem_preimage, e, glue_stop]
    by_cases h : (refl B a, refl B b, refl B c) ∈ glue T ⁻¹' N
    · rw [indicator_of_mem h, indicator_of_mem (key.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (mt key.1 h)]
  -- the left side
  have mL : Measurable fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) =>
      J (fullPath (axis r) q.2, fullPath (axis r) q.1, S04L1.shiftPath (2 * T) (fullPath (axis r) q.1)) := by
    have g := mJ.comp ((mF.comp f2).prodMk ((mF.comp f1).prodMk ((measurable_shiftPath (2 * T)).comp (mF.comp f1))))
    exact g
  have s1 : (∀ᵐ z ∂V3.prod V3, shiftC T (depth B (fullPath (axis r) z.1, fullPath (axis r) z.2)) ∉ N) ↔
      ∫⁻ w, Ψ (stopPath (2 * T) (fullPath (axis r) w), S04L1.shiftPath (2 * T) (fullPath (axis r) w)) ∂V3 = 0 := by
    have e : ∫⁻ w, Ψ (stopPath (2 * T) (fullPath (axis r) w), S04L1.shiftPath (2 * T) (fullPath (axis r) w)) ∂V3 =
        ∫⁻ q, J (fullPath (axis r) q.2, fullPath (axis r) q.1, S04L1.shiftPath (2 * T) (fullPath (axis r) q.1)) ∂V3.prod V3 := by
      rw [lintegral_prod _ mL.aemeasurable]
      simp only [Ψ, Jstop]
    rw [e, lintegral_eq_zero_iff mL]
    refine eventually_congr (ae_of_all _ fun z => ?_)
    change _ ↔ J _ = 0
    rw [J0, shift_depth]
  -- the right side
  have mK : Measurable fun b : HalfPath => MoT.Pf.S17_N17W.dens r (2 * T) b *
      ∫⁻ w, Ψ (stopPath (2 * T) (lin 1 0 r b), fullPath (axis (r + b (2 * T))) w) ∂V3 := by
    refine (MoT.Pf.S17_N17W.meas_dens _ _).mul ?_
    have h : Measurable fun q : HalfPath × (Fin 3 → HalfPath) => Ψ (stopPath (2 * T) (lin 1 0 r q.1), fullPath (axis (r + q.1 (2 * T))) q.2) := by
      have g1 : Measurable fun q : HalfPath × (Fin 3 → HalfPath) => q.1 := measurable_fst
      have g2 : Measurable fun q : HalfPath × (Fin 3 → HalfPath) => q.2 := measurable_snd
      have g3 := axis_measurable.comp (((measurable_eval (2 * T)).comp g1).const_add r)
      have g4 := measurable_fullPath_comp g3 g2
      have g5 := (measurable_stopPath (2 * T)).comp ((measurable_lin_right 1 0 r).comp g1)
      have g6 := mΨ.comp (g5.prodMk g4)
      exact g6
    exact h.lintegral_prod_right'
  rw [s1, hM, lintegral_eq_zero_iff mK, ← ae_refl_iff (B - r) (p := fun y => B - r < B → (∀ t ≤ 2 * T, y t ≤ B) → y (2 * T) < B → y ∈ Good B T N)]
  have hz : ∀ᵐ b ∂MoT.wiener, b (0 : ℝ≥0) = 0 := zero_ae
  refine eventually_congr ?_
  filter_upwards [hz] with b hb
  have hBr : B - r < B := by linarith
  have er (t : ℝ≥0) : refl (B - r) b t = B - (r + b t) := by change B - r - b t = _; ring
  have edens : MoT.Pf.S17_N17W.dens r (2 * T) b = 0 ↔ ¬ ((∀ t ≤ 2 * T, refl (B - r) b t ≤ B) ∧ refl (B - r) b (2 * T) < B) := by
    simp only [er]
    unfold MoT.Pf.S17_N17W.dens
    by_cases h : ∀ s ≤ 2 * T, 0 ≤ r + b s
    · rw [if_pos h, ENNReal.ofReal_eq_zero]
      have h1 : ∀ t ≤ 2 * T, B - (r + b t) ≤ B := fun t ht => by have := h t ht; linarith
      rw [not_and]
      constructor
      · intro h3 _ h4
        exact absurd h3 (not_le.2 (div_pos (by linarith) hr))
      · intro h3
        have := h3 h1
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    · rw [if_neg h]
      refine ⟨fun _ h3 => h fun s hs => by have := h3.1 s hs; linarith, fun _ => rfl⟩
  have mJ3 : Measurable fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) =>
      J (fullPath (axis r) q.2, lin 1 0 r b, fullPath (axis (r + b (2 * T))) q.1) := by
    have g0 : Measurable fun _ : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => lin 1 0 r b := measurable_const
    have g := mJ.comp ((mF.comp f2).prodMk (g0.prodMk ((measurable_fullPath (axis (r + b (2 * T)))).comp f1)))
    exact g
  have mJ4 : Measurable fun q : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) =>
      J (fullPath (axis r) q.1, lin 1 0 r b, fullPath (axis (r + b (2 * T))) q.2) := by
    have g := mJ3.comp measurable_swap
    exact g
  have eG : ∫⁻ w, Ψ (stopPath (2 * T) (lin 1 0 r b), fullPath (axis (r + b (2 * T))) w) ∂V3 = 0 ↔ refl (B - r) b ∈ Good B T N := by
    have e : ∫⁻ w, Ψ (stopPath (2 * T) (lin 1 0 r b), fullPath (axis (r + b (2 * T))) w) ∂V3 =
        ∫⁻ q, J (fullPath (axis r) q.1, lin 1 0 r b, fullPath (axis (r + b (2 * T))) q.2) ∂V3.prod V3 := by
      rw [lintegral_prod_symm _ mJ4.aemeasurable]
      simp only [Ψ, Jstop]
    rw [e, lintegral_eq_zero_iff mJ4]
    refine eventually_congr (ae_of_all _ fun z => ?_)
    change J _ = 0 ↔ _
    rw [J0]
    have e1 : glued B T (refl (B - r) b, z) =
        glue T (refl B (fullPath (axis r) z.1), refl B (lin 1 0 r b), refl B (fullPath (axis (r + b (2 * T))) z.2)) := by
      unfold glued tail
      have a1 : B - refl (B - r) b 0 = r := by rw [er, hb]; ring
      have a2 : B - refl (B - r) b (2 * T) = r + b (2 * T) := by rw [er]; ring
      have a3 : refl (B - r) b = refl B (lin 1 0 r b) := by
        ext t
        rw [er]
        change _ = B - (r + √1 * b t + 0 * _)
        rw [Real.sqrt_one]; ring
      simp only [a1, a2]
      rw [← a3]
    rw [e1]
  change _ * _ = 0 ↔ _
  rw [mul_eq_zero, edens, eG]
  constructor
  · rintro (h | h) _ h1 h2
    · exact absurd ⟨h1, h2⟩ h
    · exact h
  · intro h
    by_cases h3 : (∀ t ≤ 2 * T, refl (B - r) b t ≤ B) ∧ refl (B - r) b (2 * T) < B
    · exact Or.inr (h hBr h3.1 h3.2)
    · exact Or.inl h3

end CriticalFK.P35
