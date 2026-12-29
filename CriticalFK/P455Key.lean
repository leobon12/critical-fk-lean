import CriticalFK.P455Markov
import CriticalFK.P455Raw

/-! # P455, part 4. The joint law of the trunk length and the two paths up to a time -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SP}

/-- The product formula of `S42.Q11_product`. -/
def Prodk (n1 : ℝ → ℝ → ℝ≥0∞) (k : ℝ≥0∞) : Prop := ∀ᵐ p ∂volume.restrict S41.quadrant,
  ∫⁻ T in Ioi 0, n1 p.1 T * n1 p.2 T = k * ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ))

lemma shift_time (u : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ S in Ioi (0 : ℝ), f (S + u) = ∫⁻ T in Ioi u, f T := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) u).setLIntegral_comp_preimage
    (measurableSet_Ioi (a := u)) hf
  rwa [preimage_add_const_Ioi, sub_self] at h

lemma ae_line {P : ℝ × ℝ → Prop} (h : ∀ᵐ p : ℝ × ℝ, P p) : ∀ᵐ a : ℝ, ∀ᵐ T : ℝ, P (a, T) :=
  Measure.ae_ae_of_ae_prod h

lemma stop_stop {t u : ℝ≥0} (h : t ≤ u) (x : SP) : stop t (stop u x) = stop t x := by
  apply Subtype.ext; funext s
  simp [min_eq_left ((min_le_right s t).trans h)]

/-- One time `u` for the length, one earlier time `t` for the paths. -/
theorem level (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) {t u : ℝ≥0} (h : t ≤ u) :
    ∀ᵐ z : ℝ × ℝ, z ∈ S41.quadrant → ∀ F1 F2 : SP → ℝ≥0∞, Measurable F1 → Measurable F2 →
      k * ∫⁻ v in {v | (u : ℝ) < len v}, F1 (stop t (sl v.2)) * F2 (stop t (sr v.2)) ∂S07.cornerLaw z =
        ENNReal.ofReal ((z.1 + z.2) ^ 2) *
          ∫⁻ T in Ioi (u : ℝ), R n1 μ t t F1 (z.1, T) * R n1 μ t t F2 (z.2, T) := by
  have := hμ.prob
  have hk' := ae_move (ν := μ.prod μ) (l := (volume : Measure (ℝ × ℝ)))
    (c := fun q : SP × SP => (q.1.val u, q.2.val u))
    (((measurable_ev u).comp measurable_fst).prodMk ((measurable_ev u).comp measurable_snd))
    ((ae_restrict_iff' measurableSet_quadrant).1 hk)
  have hc := ae_line (consistent hn hμ hH h)
  filter_upwards [prefix_law hμ u, hk', Measure.quasiMeasurePreserving_fst.ae hc,
    Measure.quasiMeasurePreserving_snd.ae hc] with z h1 h2 h3 h4 hz F1 F2 hF1 hF2
  let f1 : SP → ℝ≥0∞ := fun w => F1 (stop t (tr z.1 w))
  let f2 : SP → ℝ≥0∞ := fun w => F2 (stop t (tr z.2 w))
  have hf1 : Measurable f1 := hF1.comp ((measurable_stop_tr t).comp measurable_prodMk_left)
  have hf2 : Measurable f2 := hF2.comp ((measurable_stop_tr t).comp measurable_prodMk_left)
  have e1 := h1 hz (fun q => F1 (stop t q.1) * F2 (stop t q.2))
    ((hF1.comp ((measurable_stop t).comp measurable_fst)).mul
      (hF2.comp ((measurable_stop t).comp measurable_snd)))
  simp only [stop_stop h] at e1
  have hW : ∀ a : ℝ, Measurable fun p : (SP × SP) × ℝ => W n1 u (a, p.2 + u) p.1.1 := fun a =>
    (measurable_W hn u).comp ((measurable_const.prodMk (measurable_snd.add_const _)).prodMk
      measurable_fst.fst)
  have hW' : ∀ a : ℝ, Measurable fun p : (SP × SP) × ℝ => W n1 u (a, p.2 + u) p.1.2 := fun a =>
    (measurable_W hn u).comp ((measurable_const.prodMk (measurable_snd.add_const _)).prodMk
      measurable_fst.snd)
  have hdm : Measurable fun q : SP × SP => dens u z q * (f1 q.1 * f2 q.2) :=
    (measurable_dens u z).mul ((hf1.comp measurable_fst).mul (hf2.comp measurable_snd))
  have hR : ∀ F : SP → ℝ≥0∞, Measurable F → ∀ a : ℝ, Measurable fun T : ℝ => R n1 μ u t F (a, T) :=
    fun F hF a => (measurable_R hn u t hF).comp measurable_prodMk_left
  rw [e1]
  calc k * ∫⁻ q, dens u z q * (f1 q.1 * f2 q.2) ∂μ.prod μ
      = ∫⁻ q, k * (dens u z q * (f1 q.1 * f2 q.2)) ∂μ.prod μ := (lintegral_const_mul _ hdm).symm
    _ = ∫⁻ q, ENNReal.ofReal ((z.1 + z.2) ^ 2) * (∫⁻ S in Ioi (0 : ℝ),
          (W n1 u (z.1, S + u) q.1 * f1 q.1) * (W n1 u (z.2, S + u) q.2 * f2 q.2)) ∂μ.prod μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [h2] with q h2
        by_cases hs : Srv u (z.1, q.1) ∧ Srv u (z.2, q.2)
        · have h2 := h2 ⟨hs.1.pos u le_rfl, hs.2.pos u le_rfl⟩
          simp only [W, dens, if_pos hs, if_pos hs.1, if_pos hs.2, add_sub_cancel_right]
          have hm : Measurable fun S : ℝ => n1 (z.1 + q.1.val u) S * n1 (z.2 + q.2.val u) S :=
            (hn.comp measurable_prodMk_left).mul (hn.comp measurable_prodMk_left)
          have e : ∀ S : ℝ, n1 (z.1 + q.1.val u) S * f1 q.1 * (n1 (z.2 + q.2.val u) S * f2 q.2) =
              n1 (z.1 + q.1.val u) S * n1 (z.2 + q.2.val u) S * (f1 q.1 * f2 q.2) := fun S => by ring
          simp only [e]
          rw [lintegral_mul_const _ hm]
          have h2' : ∫⁻ T in Ioi (0 : ℝ), n1 (z.1 + q.1.val u) T * n1 (z.2 + q.2.val u) T =
            k * ENNReal.ofReal ((z.1 + q.1.val u + (z.2 + q.2.val u)) ^ (-2 : ℝ)) := h2
          rw [h2']
          ring
        · have e : ∀ S : ℝ, (W n1 u (z.1, S + u) q.1 * f1 q.1) * (W n1 u (z.2, S + u) q.2 * f2 q.2) = 0 := by
            intro S
            unfold W
            rcases not_and_or.1 hs with hs | hs <;> simp [hs]
          simp [e, dens, hs]
    _ = ENNReal.ofReal ((z.1 + z.2) ^ 2) * ∫⁻ q, (∫⁻ S in Ioi (0 : ℝ),
          (W n1 u (z.1, S + u) q.1 * f1 q.1) * (W n1 u (z.2, S + u) q.2 * f2 q.2)) ∂μ.prod μ := by
        refine lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := fun p : (SP × SP) × ℝ =>
          (W n1 u (z.1, p.2 + u) p.1.1 * f1 p.1.1) * (W n1 u (z.2, p.2 + u) p.1.2 * f2 p.1.2)) ?_)
        exact ((hW z.1).mul (hf1.comp measurable_fst.fst)).mul ((hW' z.2).mul (hf2.comp measurable_fst.snd))
    _ = ENNReal.ofReal ((z.1 + z.2) ^ 2) * ∫⁻ S in Ioi (0 : ℝ),
          R n1 μ u t F1 (z.1, S + u) * R n1 μ u t F2 (z.2, S + u) := by
        rw [lintegral_lintegral_swap]
        · congr 1
          refine lintegral_congr fun S => ?_
          exact lintegral_prod_mul ((measurable_W_right hn _ _).mul hf1).aemeasurable
            ((measurable_W_right hn _ _).mul hf2).aemeasurable
        · exact (((hW z.1).mul (hf1.comp measurable_fst.fst)).mul
            ((hW' z.2).mul (hf2.comp measurable_fst.snd))).aemeasurable
    _ = ENNReal.ofReal ((z.1 + z.2) ^ 2) * ∫⁻ T in Ioi (u : ℝ),
          R n1 μ u t F1 (z.1, T) * R n1 μ u t F2 (z.2, T) := by
        exact congrArg (ENNReal.ofReal ((z.1 + z.2) ^ 2) * ·) (shift_time (u : ℝ)
          (f := fun T => R n1 μ u t F1 (z.1, T) * R n1 μ u t F2 (z.2, T)) ((hR F1 hF1 z.1).mul (hR F2 hF2 z.2)))
    _ = _ := by
        congr 1
        refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
        filter_upwards [h3, h4] with T h3 h4 hT
        rw [h3 hT F1 hF1, h4 hT F2 hF2]

/-- **Key formula**: joint law of the length and of the two paths up to `t`, on `t < T`. -/
theorem key (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) (t : ℝ≥0) :
    ∀ᵐ z : ℝ × ℝ, z ∈ S41.quadrant → ∀ (g : ℝ → ℝ≥0∞) (E1 E2 : Set SP), Measurable g → MeasurableSet E1 →
      MeasurableSet E2 →
      k * ∫⁻ v in {v | (t : ℝ) < len v}, g (len v) *
          (E1.indicator 1 (stop t (sl v.2)) * E2.indicator 1 (stop t (sr v.2))) ∂S07.cornerLaw z =
        ENNReal.ofReal ((z.1 + z.2) ^ 2) * ∫⁻ T in Ioi (t : ℝ), g T *
          (R n1 μ t t (E1.indicator 1) (z.1, T) * R n1 μ t t (E2.indicator 1) (z.2, T)) := by
  have := hμ.prob
  have h1 : ∀ a : ℚ, _ := fun a => level hn hμ hH hk (le_max_left t (a : ℝ).toNNReal)
  filter_upwards [ae_all_iff.2 h1, level hn hμ hH hk (le_refl t)] with z h1 h2 hz g E1 E2 hg hE1 hE2
  have := (P149.L5_1_of.2 z hz).1.1
  have hF1 : Measurable (E1.indicator (1 : SP → ℝ≥0∞)) := measurable_one.indicator hE1
  have hF2 : Measurable (E2.indicator (1 : SP → ℝ≥0∞)) := measurable_one.indicator hE2
  have h1 := fun a => h1 a hz _ _ hF1 hF2
  have h2 := h2 hz _ _ hF1 hF2
  set ψ : S07.CornerPath → ℝ≥0∞ := fun v => E1.indicator 1 (stop t (sl v.2)) * E2.indicator 1 (stop t (sr v.2))
  set ρ : ℝ → ℝ≥0∞ := fun T => R n1 μ t t (E1.indicator 1) (z.1, T) * R n1 μ t t (E2.indicator 1) (z.2, T)
  have hψ : Measurable ψ := (hF1.comp ((measurable_stop t).comp (measurable_sl.comp measurable_snd))).mul
    (hF2.comp ((measurable_stop t).comp (measurable_sr.comp measurable_snd)))
  have hρ : Measurable ρ := ((measurable_R hn t t hF1).comp measurable_prodMk_left).mul
    ((measurable_R hn t t hF2).comp measurable_prodMk_left)
  have hψ1 : ∀ v, ψ v ≤ 1 := fun v => mul_le_one' (indicator_le_self' (fun _ _ => zero_le) _)
    (indicator_le_self' (fun _ _ => zero_le) _)
  let Q := (S07.cornerLaw z).restrict {v | (t : ℝ) < len v}
  let ν1 : Measure ℝ := k • (Q.withDensity ψ).map len
  let ν2 : Measure ℝ := ENNReal.ofReal ((z.1 + z.2) ^ 2) • (volume.restrict (Ioi (t : ℝ))).withDensity ρ
  have hv1 : ν1 univ = k * ∫⁻ v, ψ v ∂Q := by
    simp only [ν1, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply measurable_len .univ, preimage_univ, withDensity_apply _ .univ, Measure.restrict_univ]
  have hfin : IsFiniteMeasure ν1 := by
    refine ⟨?_⟩
    rw [hv1]
    refine ENNReal.mul_lt_top hkt ((lintegral_mono hψ1).trans_lt ?_)
    rw [lintegral_one]; exact measure_lt_top _ _
  have he : ν1 = ν2 := by
    refine ext_of_generate_finite _ ?_ Real.isPiSystem_Ioi_rat ?_ ?_
    · rw [← Real.borel_eq_generateFrom_Ioi_rat]; exact BorelSpace.measurable_eq
    · intro s hs
      obtain ⟨a, ha⟩ := mem_iUnion.1 hs
      rw [mem_singleton_iff] at ha
      subst ha
      have hu : ((max t (a : ℝ).toNNReal : ℝ≥0) : ℝ) = max (t : ℝ) a := by
        rw [NNReal.coe_max, Real.coe_toNNReal']
        rcases le_total (a : ℝ) 0 with h | h
        · rw [max_eq_right h, max_eq_left (NNReal.coe_nonneg t), max_eq_left (h.trans (NNReal.coe_nonneg t))]
        · rw [max_eq_left h]
      have h1 := h1 a
      rw [hu] at h1
      have s1 : {v : S07.CornerPath | max (t : ℝ) a < len v} = len ⁻¹' Ioi (a : ℝ) ∩ {v | (t : ℝ) < len v} := by
        ext v; simp [and_comm]
      have s2 : Ioi (max (t : ℝ) a) = Ioi (a : ℝ) ∩ Ioi (t : ℝ) := by ext x; simp [and_comm]
      simp only [ν1, ν2, Measure.smul_apply, smul_eq_mul]
      rw [Measure.map_apply measurable_len measurableSet_Ioi,
        withDensity_apply _ (measurable_len measurableSet_Ioi), withDensity_apply _ measurableSet_Ioi,
        Measure.restrict_restrict (measurable_len measurableSet_Ioi), Measure.restrict_restrict measurableSet_Ioi,
        ← s1, ← s2]
      exact h1
    · rw [hv1]
      simp only [ν2, Measure.smul_apply, smul_eq_mul]
      rw [withDensity_apply _ .univ, Measure.restrict_univ]
      exact h2
  have h3 := congrArg (fun ν : Measure ℝ => ∫⁻ T, g T ∂ν) he
  simp only [ν1, ν2, lintegral_smul_measure, smul_eq_mul] at h3
  have h4 : ∫⁻ v, g (len v) ∂Q.withDensity ψ = ∫⁻ v, (ψ * fun v => g (len v)) v ∂Q :=
    lintegral_withDensity_eq_lintegral_mul _ hψ (hg.comp measurable_len)
  rw [lintegral_map hg measurable_len, h4, lintegral_withDensity_eq_lintegral_mul _ hρ hg] at h3
  simp only [Pi.mul_apply, Function.comp_apply, mul_comm (ψ _), mul_comm (ρ _)] at h3
  exact h3

end CriticalFK.P455
