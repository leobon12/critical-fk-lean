import CriticalFK.S41Defs
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! P284: the density of the two lengths and the disintegration (clauses 5 to 8 of `Q3_chain`), for a measure `M` on the plane and a map to it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

theorem measurableSet_quadrant : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

/-- What the law of the two lengths satisfies. -/
structure DL (b : ℝ) (M : Measure (ℝ × ℝ)) : Prop where
  sf : SigmaFinite M
  ac : M ≪ volume
  compl : M quadrantᶜ = 0
  pos : ∀ A : Set (ℝ × ℝ), MeasurableSet A → A ⊆ quadrant → M A = 0 → volume A = 0
  swap : M.map Prod.swap = M
  scale : ∀ t : ℝ, 0 < t → ∀ g : ℝ × ℝ → ℝ≥0∞, Measurable g → ∫⁻ p, g p ∂M = ENNReal.ofReal (t ^ b) * ∫⁻ p, g (t * p.1, t * p.2) ∂M

variable {b : ℝ} {M : Measure (ℝ × ℝ)}

theorem DL.eq_dens (H : DL b M) : M = volume.withDensity (M.rnDeriv volume) := by
  have := H.sf
  exact (Measure.withDensity_rnDeriv_eq M volume H.ac).symm

/-- Clause 5. -/
theorem DL.eq_quad (H : DL b M) : M = (volume.restrict quadrant).withDensity (M.rnDeriv volume) := by
  rw [← restrict_withDensity measurableSet_quadrant, ← H.eq_dens]
  exact (Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (by rw [H.compl]) |> fun h => by simpa using h)).symm

theorem DL.dens_pos (H : DL b M) : ∀ᵐ p ∂volume.restrict quadrant, 0 < M.rnDeriv volume p := by
  have m0 : MeasurableSet {p | M.rnDeriv volume p = 0} := Measure.measurable_rnDeriv M volume (measurableSet_singleton 0)
  rw [ae_restrict_iff' measurableSet_quadrant]
  have h1 : M ({p | M.rnDeriv volume p = 0} ∩ quadrant) = 0 := by
    refine measure_mono_null inter_subset_left ?_
    rw [H.eq_dens, withDensity_apply _ (by rw [← H.eq_dens]; exact m0)]
    rw [← H.eq_dens]
    exact (setLIntegral_congr_fun m0 (g := fun _ => 0) fun p hp => hp).trans lintegral_zero
  have h2 := H.pos _ (m0.inter measurableSet_quadrant) inter_subset_right h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with p hp hQ
  exact pos_iff_ne_zero.2 fun h0 => hp ⟨h0, hQ⟩

theorem DL.dens_lt (H : DL b M) : ∀ᵐ p, M.rnDeriv volume p < ⊤ := by
  have := H.sf
  exact Measure.rnDeriv_lt_top M volume

/-- A density of `M` is the density. -/
theorem DL.unique (H : DL b M) {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) (h : M = volume.withDensity f) : f =ᵐ[volume] M.rnDeriv volume := by
  have := H.sf
  have h1 := Measure.rnDeriv_withDensity (volume : Measure (ℝ × ℝ)) hf
  rw [← h] at h1
  exact h1.symm

theorem DL.dens_swap (H : DL b M) : ∀ᵐ p, M.rnDeriv volume p.swap = M.rnDeriv volume p := by
  have mf := Measure.measurable_rnDeriv M volume
  refine H.unique (f := fun p => M.rnDeriv volume p.swap) (mf.comp measurable_swap) ?_
  refine Measure.ext fun A hA => ?_
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := Measure.measurePreserving_swap
  have h1 : ∫⁻ p in A, M.rnDeriv volume p.swap = ∫⁻ p in Prod.swap ⁻¹' A, M.rnDeriv volume p := by
    have := hs.setLIntegral_comp_preimage (s := Prod.swap ⁻¹' A) (measurable_swap hA) mf
    rwa [← preimage_comp, show (Prod.swap ∘ Prod.swap : ℝ × ℝ → ℝ × ℝ) = id from Prod.swap_swap_eq, preimage_id] at this
  rw [withDensity_apply _ hA, h1, ← withDensity_apply _ (measurable_swap hA), ← H.eq_dens]
  conv_lhs => rw [← H.swap]
  exact Measure.map_apply measurable_swap hA

theorem lint_scale {t : ℝ} (ht : 0 < t) (g : ℝ × ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ p : ℝ × ℝ, g p = ENNReal.ofReal (t ^ 2) * ∫⁻ p : ℝ × ℝ, g (t * p.1, t * p.2) := by
  have h := Measure.map_addHaar_smul (volume : Measure (ℝ × ℝ)) ht.ne'
  have h2 := congrArg (fun m : Measure (ℝ × ℝ) => ∫⁻ p, g p ∂m) h
  simp only [lintegral_map hg (measurable_const_smul t), lintegral_smul_measure] at h2
  have e : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h0 : 0 < t ^ 2 := by positivity
  rw [e, abs_of_pos (inv_pos.2 h0)] at h2
  have h3 : ∫⁻ p : ℝ × ℝ, g (t * p.1, t * p.2) = ENNReal.ofReal (t ^ 2)⁻¹ * ∫⁻ p, g p := h2
  rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul]

/-- Clause 7: degree `b - 2`. -/
theorem DL.dens_scale (H : DL b M) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ p : ℝ × ℝ, M.rnDeriv volume (t * p.1, t * p.2) = ENNReal.ofReal (t ^ (b - 2)) * M.rnDeriv volume p := by
  have mf := Measure.measurable_rnDeriv M volume
  have mt : ∀ s : ℝ, Measurable fun p : ℝ × ℝ => (s * p.1, s * p.2) := fun s => (measurable_fst.const_mul s).prodMk (measurable_snd.const_mul s)
  have h0 : 0 < t ^ (2 - b) := Real.rpow_pos_of_pos ht _
  have h1 : (fun p : ℝ × ℝ => ENNReal.ofReal (t ^ (2 - b)) * M.rnDeriv volume (t * p.1, t * p.2)) =ᵐ[volume] M.rnDeriv volume := by
    refine H.unique ((mf.comp (mt t)).const_mul _) (Measure.ext fun A hA => ?_)
    let g : ℝ × ℝ → ℝ≥0∞ := fun p => A.indicator 1 (t⁻¹ * p.1, t⁻¹ * p.2)
    have mg : Measurable g := (measurable_one.indicator hA).comp (mt _)
    have eg : ∀ p : ℝ × ℝ, g (t * p.1, t * p.2) = A.indicator 1 p := fun p => by
      simp only [g, inv_mul_cancel_left₀ ht.ne']
    have h2 := H.scale t ht g mg
    simp only [eg] at h2
    rw [lintegral_indicator_one hA] at h2
    have h3 : ∫⁻ p, g p ∂M = ∫⁻ p, M.rnDeriv volume p * g p := by
      conv_lhs => rw [H.eq_dens]
      exact lintegral_withDensity_eq_lintegral_mul _ mf mg
    rw [h3, lint_scale ht (fun p => M.rnDeriv volume p * g p) (mf.mul mg)] at h2
    simp only [eg] at h2
    have h4 : ∫⁻ p : ℝ × ℝ, M.rnDeriv volume (t * p.1, t * p.2) * A.indicator 1 p = ∫⁻ p in A, M.rnDeriv volume (t * p.1, t * p.2) := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun p => ?_
      by_cases hp : p ∈ A <;> simp [hp]
    rw [h4] at h2
    rw [withDensity_apply _ hA, lintegral_const_mul (f := fun p : ℝ × ℝ => M.rnDeriv volume (t * p.1, t * p.2)) _ (mf.comp (mt t))]
    have hb : 0 < t ^ b := Real.rpow_pos_of_pos ht _
    have e2 : t ^ (2 - b) = (t ^ b)⁻¹ * t ^ 2 := by
      rw [sub_eq_neg_add, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_two]
    rw [e2, ENNReal.ofReal_mul (inv_pos.2 hb).le, mul_assoc, h2, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hb).le,
      inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one, one_mul]
  filter_upwards [h1] with p hp
  rw [← hp, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, show b - 2 + (2 - b) = 0 by ring, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]

/-- Clause 8: disintegration with respect to the area. -/
theorem kernel_of {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {N : Measure X} [SFinite N] {ℓ : X → ℝ × ℝ} (hℓ : Measurable ℓ)
    (H : DL b (N.map ℓ)) : ∃ K, IsLengthKernel N ℓ K := by
  have := H.sf
  set M := N.map ℓ with hM
  by_cases hX : Nonempty X
  swap
  · rw [not_nonempty_iff] at hX
    have h0 : N = 0 := Measure.eq_zero_of_isEmpty N
    refine ⟨fun _ => 0, measurable_const, .of_forall fun p => ⟨inferInstance, by simp⟩, ?_⟩
    rw [h0]
    refine Measure.ext fun A hA => ?_
    rw [Measure.bind_apply hA measurable_const.aemeasurable]; simp
  obtain ⟨g, g0, mg, hg⟩ := exists_pos_lintegral_lt_of_sigmaFinite M (ε := 1) one_ne_zero
  let f := M.rnDeriv volume
  have mf : Measurable f := Measure.measurable_rnDeriv M volume
  let w : ℝ × ℝ → ℝ≥0∞ := fun p => (g p : ℝ≥0∞)
  have mw : Measurable w := mg.coe_nnreal_ennreal
  have w0 : ∀ p, w p ≠ 0 := fun p => ENNReal.coe_ne_zero.2 (g0 p).ne'
  have wt : ∀ p, w p ≠ ⊤ := fun p => ENNReal.coe_ne_top
  let ρ : Measure ((ℝ × ℝ) × X) := (N.withDensity fun x => w (ℓ x)).map fun x => (ℓ x, x)
  have mp : Measurable fun x : X => (ℓ x, x) := hℓ.prodMk measurable_id
  have lρ : ∀ G : (ℝ × ℝ) × X → ℝ≥0∞, Measurable G → ∫⁻ q, G q ∂ρ = ∫⁻ x, w (ℓ x) * G (ℓ x, x) ∂N := fun G hG => by
    rw [lintegral_map hG mp]
    exact lintegral_withDensity_eq_lintegral_mul N (mw.comp hℓ) (hG.comp mp)
  have fρ : IsFiniteMeasure ρ := ⟨by
    rw [← lintegral_one, lρ _ measurable_const]
    simp only [mul_one]
    rw [← lintegral_map mw hℓ]; exact hg.trans ENNReal.one_lt_top⟩
  have eρ : ρ.fst = (volume.restrict quadrant).withDensity (f * w) := by
    refine Measure.ext fun A hA => ?_
    rw [withDensity_mul _ mf mw, ← H.eq_quad, withDensity_apply _ hA, Measure.fst_apply hA, ← lintegral_indicator_one (measurable_fst hA),
      lρ _ (measurable_one.indicator (measurable_fst hA)), ← lintegral_indicator hA, lintegral_map (mw.indicator hA) hℓ]
    refine lintegral_congr fun x => ?_
    by_cases hx : ℓ x ∈ A
    · rw [indicator_of_mem (show (ℓ x, x) ∈ Prod.fst ⁻¹' A from hx), indicator_of_mem hx]; simp
    · rw [indicator_of_notMem (show (ℓ x, x) ∉ Prod.fst ⁻¹' A from hx), indicator_of_notMem hx, mul_zero]
  let κ := ρ.condKernel
  have dρ : ρ.fst ⊗ₘ κ = ρ := ρ.disintegrate ρ.condKernel
  let K : ℝ × ℝ → Measure X := fun p => f p • κ p
  have mK : Measurable K := Measure.measurable_of_measurable_coe _ fun A hA => by
    show Measurable fun p => f p * κ p A
    exact mf.mul (κ.measurable_coe hA)
  have fpos := H.dens_pos
  refine ⟨K, mK, ?_, ?_⟩
  · have h1 : ∀ᵐ q ∂ρ, ℓ q.2 = q.1 := by
      exact (ae_map_iff (p := fun q : (ℝ × ℝ) × X => ℓ q.2 = q.1) mp.aemeasurable (measurableSet_eq_fun (hℓ.comp measurable_snd) measurable_fst)).2
        (.of_forall fun x => rfl)
    rw [← dρ] at h1
    have h2 := Measure.ae_ae_of_ae_compProd h1
    rw [eρ, ae_withDensity_iff (mf.mul mw)] at h2
    filter_upwards [h2, fpos, ae_restrict_of_ae H.dens_lt] with p a c d
    refine ⟨⟨?_⟩, Measure.ae_smul_measure (a (mul_ne_zero (ne_of_gt c) (w0 p))) _⟩
    show f p * κ p univ < ⊤
    exact ENNReal.mul_lt_top d (measure_lt_top _ _)
  · refine Measure.ext fun A hA => ?_
    rw [Measure.bind_apply hA mK.aemeasurable]
    have mG : Measurable fun q : (ℝ × ℝ) × X => (w q.1)⁻¹ * A.indicator 1 q.2 := (mw.comp measurable_fst).inv.mul ((measurable_one.indicator hA).comp measurable_snd)
    have h1 := lρ _ mG
    have h2 : ∫⁻ x, w (ℓ x) * ((w (ℓ x))⁻¹ * A.indicator 1 x) ∂N = N A := by
      rw [← lintegral_indicator_one hA]
      refine lintegral_congr fun x => ?_
      rw [← mul_assoc, ENNReal.mul_inv_cancel (w0 _) (wt _), one_mul]
    rw [← h2, ← h1]
    conv_lhs => rw [← dρ]
    rw [Measure.lintegral_compProd mG, eρ]
    refine (lintegral_withDensity_eq_lintegral_mul _ (mf.mul mw) mG.lintegral_kernel_prod_right').trans (lintegral_congr fun p => ?_)
    show f p * w p * ∫⁻ x, (w p)⁻¹ * A.indicator 1 x ∂κ p = f p * κ p A
    rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA, mul_assoc, ← mul_assoc (w p),
      ENNReal.mul_inv_cancel (w0 _) (wt _), one_mul]

end CriticalFK.P284
