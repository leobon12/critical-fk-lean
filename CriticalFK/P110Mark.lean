import CriticalFK.P110Gauge
import CriticalFK.P101DiskLaw
import CriticalFK.P88Canon
import MoT.S33P1B

/-! P110: two marks sampled from the length of the disk field, for functionals of the field which do not change under
translations of the strip. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Real
namespace CriticalFK.P110
open CriticalFK.S04 MoT.S33P1 MoT.For

variable {γ s : ℝ}

/-- The law of the field of the disk. -/
def stripLaw (γ s : ℝ) : Measure StripField := (shapeLaw γ).map (S04.diskField γ s)

theorem measurable_field (γ s : ℝ) : Measurable (S04.diskField γ s) :=
  measurable_fst.comp ((P101.measurable_state γ).comp measurable_prodMk_left)

theorem strip_prob (hγ : Subcritical γ ∨ γ = 2) (s : ℝ) : IsProbabilityMeasure (stripLaw γ s) := by
  have := P101.shape_prob hγ
  exact (Measure.isProbabilityMeasure_map_iff (measurable_field γ s).aemeasurable).2 this

theorem disk_eq (γ s : ℝ) : diskLaw γ s = (stripLaw γ s).map (diskState γ) :=
  (Measure.map_map (P101.measurable_diskState γ) (measurable_field γ s)).symm

theorem half_eq (γ s : ℝ) : diskHalfLaw γ s = (stripLaw γ s).map (ofStrip γ) :=
  (Measure.map_map (P91.measurable_ofStrip γ) (measurable_field γ s)).symm

theorem shape_ac (γ : ℝ) : shapeLaw γ ≪ stripNoiseLaw := by
  unfold shapeLaw
  split_ifs
  · exact Measure.AbsolutelyContinuous.rfl
  · exact withDensity_absolutelyContinuous _ _

theorem range_le (hγ : Subcritical γ ∨ γ = 2) : 0 < γ ∧ γ ≤ 2 := by
  rcases hγ with h | rfl
  · exact ⟨(Real.sqrt_nonneg _).trans_lt h.1, h.2.le⟩
  · exact ⟨two_pos, le_rfl⟩

/-- **The centre of the disk.** -/
theorem strip_centre (hγ : Subcritical γ ∨ γ = 2) (s : ℝ) : ∃ T C, Centred γ (stripLaw γ s) T C := by
  have := P101.shape_prob hγ
  refine exists_centre γ (S03F2.ae_law (measurable_field γ s) ?_)
  exact (shape_ac γ).ae_le (centre_zero (range_le hγ).1 (range_le hγ).2 _)

theorem strip_good (hL : S04.L4_4_limit) (hγ : Subcritical γ ∨ γ = 2) (hs : 0 < s) :
    ∀ᵐ H ∂stripLaw γ s, CircleLength (diskState γ H).2.2 s :=
  ae_of_ae_map (P101.measurable_diskState γ).aemeasurable (by rw [← disk_eq]; exact P101.disk_good hL hγ hs)

theorem marking (hL : S04.L4_4_limit) (hγ : Subcritical γ ∨ γ = 2) (hs : 0 < s) : MarkingIdentity γ s := by
  rcases hγ with h | rfl
  · exact P91.marking_identity h hs
  · exact (hL s hs).1

theorem version_coe {μ : Measure ℂ} (h : (finiteVersion μ : Measure ℂ) univ ≠ 0) :
    (finiteVersion μ : Measure ℂ) = μ ∧ IsFiniteMeasure μ := by
  by_cases hf : IsFiniteMeasure μ
  · exact ⟨P91.finiteVersion_coe μ, hf⟩
  · have h0 : finiteVersion μ = 0 := by unfold finiteVersion; exact dite_eq_right hf
    exact absurd (by rw [h0]; simp) h

/-- The boundary measure of a good state, read on the line. -/
theorem state_len (hs : 0 < s) {H : StripField} (hH : CircleLength (diskState γ H).2.2 s) :
    ((diskState γ H).2.2 : Measure ℂ) = (halfLength γ (ofStrip γ H)).map P91.bd ∧
      IsFiniteMeasure (halfLength γ (ofStrip γ H)) := by
  have e : (diskState γ H).2.2 = finiteVersion ((halfLength γ (ofStrip γ H)).map P91.bd) := P91.lengthState_eq γ H
  have h0 : ((diskState γ H).2.2 : Measure ℂ) univ ≠ 0 := by
    rw [hH.2.1]; exact (ENNReal.ofReal_pos.2 hs).ne'
  rw [e] at h0
  obtain ⟨h1, h2⟩ := version_coe h0
  refine ⟨by rw [e]; exact h1, ⟨?_⟩⟩
  have := h2.measure_univ_lt_top
  rwa [Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ] at this

theorem half_zero (hγ : γ ≤ 2) (h : HField) : halfLength γ h {0} = 0 := by
  have h1 := (P88.initial_fin hγ ({0}ᶜ : Set ℝ) h).1
  rw [compl_compl] at h1
  unfold halfLength
  rw [Measure.smul_apply, h1, smul_zero]

/-- The real coordinate of a point of the circle. -/
def cinv (z : ℂ) : ℝ := (uncayley z).re

theorem measurable_cinv : Measurable cinv := by unfold cinv uncayley; fun_prop

theorem uncayley_cayley {z : ℂ} (hz : z + Complex.I ≠ 0) : uncayley (S04.cayley z) = z := by
  have h1 : 1 - S04.cayley z = 2 * Complex.I / (z + Complex.I) := by unfold S04.cayley; field_simp; ring
  have h2 : 1 + S04.cayley z = 2 * z / (z + Complex.I) := by unfold S04.cayley; field_simp; ring
  unfold uncayley
  rw [h1, h2]
  have := Complex.I_ne_zero
  field_simp

theorem cinv_cayley (x : ℝ) : cinv (S04.cayley x) = x := by
  unfold cinv; rw [uncayley_cayley (P91.den_ne x)]; simp

theorem cinv_bd {x : ℝ} (hx : x ≠ 0) : cinv (P91.bd x) = x := by rw [P91.bd_ne hx, cinv_cayley]

/-- The field seen from the marks `x` and `y`: they go to the two ends. -/
def mk (γ : ℝ) (H : StripField) (x y : ℂ) : StripField :=
  toStrip γ (mv γ (ofStrip γ H) (cinv x) (cinv y))

theorem measurable_toStrip (γ : ℝ) : Measurable (toStrip γ) := measurable_chg γ S06O2.conf_exp

theorem measurable_mk (γ : ℝ) : Measurable fun q : StripField × (ℂ × ℂ) => mk γ q.1 q.2.1 q.2.2 := by
  have h : Measurable fun q : StripField × (ℂ × ℂ) => (ofStrip γ q.1, (cinv q.2.1, cinv q.2.2)) :=
    ((P91.measurable_ofStrip γ).comp measurable_fst).prodMk
      ((measurable_cinv.comp measurable_snd.fst).prodMk (measurable_cinv.comp measurable_snd.snd))
  exact (measurable_toStrip γ).comp ((measurable_mv γ).comp h)

/-- A dilation of the half-plane is a translation of the strip. -/
theorem strip_dil (γ : ℝ) (h : HField) {a : ℝ} (ha : 0 < a) :
    toStrip γ (chg γ hWin (affChart a 0) h) = tra γ (Real.log a) (toStrip γ h) := by
  have h1 : affChart a 0 = mulChart a := aff_zero a
  rw [h1]
  unfold toStrip tra
  rw [chg_comp γ (conf_mul_half ha) S06O2.conf_exp, chg_comp γ S06O2.conf_exp (conf_tra _)]
  refine SRO5.chg_congr γ h fun z _ => ?_
  simp only [Function.comp, mulChart, Complex.exp_add]
  rw [← Complex.ofReal_exp, Real.exp_log ha, mul_comm]

theorem line_int (c : ℝ≥0∞) {m : Measure ℝ} [IsFiniteMeasure m] (h0 : ∀ᵐ a ∂m, a ≠ 0) {G : ℝ × ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ x, ∫⁻ y, G (cinv x, cinv y) ∂(c • m.map P91.bd) ∂(c • m.map P91.bd) = c ^ 2 * ∫⁻ b, ∫⁻ a, G (a, b) ∂m ∂m := by
  have h4 : ∀ x : ℂ, ∫⁻ y, G (cinv x, cinv y) ∂(c • m.map P91.bd) = c * ∫⁻ b, G (cinv x, b) ∂m := fun x => by
    rw [lintegral_smul_measure, lintegral_map (f := fun y => G (cinv x, cinv y))
      (hG.comp (measurable_const.prodMk measurable_cinv)) P91.measurable_bd, smul_eq_mul]
    congr 1
    exact lintegral_congr_ae (h0.mono fun b hb => by simp only [cinv_bd hb])
  have m5 : Measurable fun a : ℝ => ∫⁻ b, G (a, b) ∂m := hG.lintegral_prod_right'
  have h6 : ∫⁻ a, c * ∫⁻ b, G (cinv (P91.bd a), b) ∂m ∂m = c * ∫⁻ a, ∫⁻ b, G (a, b) ∂m ∂m := by
    rw [← lintegral_const_mul _ m5]
    exact lintegral_congr_ae (h0.mono fun a ha => by simp only [cinv_bd ha])
  rw [lintegral_congr h4, lintegral_smul_measure, lintegral_map (f := fun x => c * ∫⁻ b, G (cinv x, b) ∂m)
    ((m5.comp measurable_cinv).const_mul _) P91.measurable_bd, smul_eq_mul, h6, ← mul_assoc, ← sq]
  congr 1
  exact lintegral_lintegral_swap (f := fun a b => G (a, b)) hG.aemeasurable

/-- The inner integral: two samples from the length measure, read on the line. -/
theorem inner_int (hγ : γ ≤ 2) (hs : 0 < s) {Φ : StripField → ℝ≥0∞} (hΦ : Measurable Φ) {H : StripField}
    (hH : CircleLength (diskState γ H).2.2 s) :
    ∫⁻ x, ∫⁻ y, Φ (mk γ H x y) ∂lengthProbability (diskState γ H).2.2 ∂lengthProbability (diskState γ H).2.2 =
      (ENNReal.ofReal s)⁻¹ ^ 2 * ∫⁻ b, ∫⁻ a, Φ (toStrip γ (mv γ (ofStrip γ H) a b))
        ∂halfLength γ (ofStrip γ H) ∂halfLength γ (ofStrip γ H) := by
  obtain ⟨h1, h2⟩ := state_len hs hH
  have h0 : ∀ᵐ a ∂halfLength γ (ofStrip γ H), a ≠ 0 := by
    rw [ae_iff]; simpa using half_zero hγ (ofStrip γ H)
  have h3 : lengthProbability ((diskState γ H).2.2 : Measure ℂ) =
      (ENNReal.ofReal s)⁻¹ • (halfLength γ (ofStrip γ H)).map P91.bd := by
    unfold lengthProbability; rw [hH.2.1, h1]
  have mk2 : Measurable fun q : ℝ × ℝ => Φ (toStrip γ (mv γ (ofStrip γ H) q.1 q.2)) :=
    hΦ.comp ((measurable_toStrip γ).comp ((measurable_mv γ).comp measurable_prodMk_left))
  rw [h3]
  exact line_int _ h0 mk2

/-- The strip and the half-plane carry the same fields. -/
def stripEquiv (γ : ℝ) : StripField ≃ᵐ HField where
  toFun := ofStrip γ
  invFun := toStrip γ
  left_inv := S06P9.toStrip_ofStrip γ
  right_inv := S06P9.ofStrip_toStrip γ
  measurable_toFun := P91.measurable_ofStrip γ
  measurable_invFun := measurable_toStrip γ

theorem half_int (γ s : ℝ) (f : HField → ℝ≥0∞) : ∫⁻ h, f h ∂diskHalfLaw γ s = ∫⁻ H, f (ofStrip γ H) ∂stripLaw γ s := by
  rw [half_eq]; exact (stripEquiv γ).measurableEmbedding.lintegral_map f

theorem marked_int (hL : S04.L4_4_limit) (hγ : Subcritical γ ∨ γ = 2) (hs : 0 < s) {Φ : StripField → ℝ≥0∞}
    (hΦ : Measurable Φ) (hinv : ∀ h t, Φ (tra γ t h) = Φ h) :
    ∫⁻ H, ∫⁻ x, ∫⁻ y, Φ (mk γ H x y) ∂lengthProbability (diskState γ H).2.2 ∂lengthProbability (diskState γ H).2.2
      ∂stripLaw γ s = ∫⁻ H, Φ H ∂stripLaw γ s := by
  obtain ⟨F, hF, hFe⟩ := exists_lift (γ := γ) (G := fun h => Φ (toStrip γ h)) (hΦ.comp (measurable_toStrip γ))
    fun h a ha => by rw [strip_dil γ h ha, hinv]
  have hI := marking hL hγ hs F (fun _ => 1) hF measurable_const (fun _ => ENNReal.one_ne_top) fun _ _ _ => rfl
  simp only [one_mul, hFe] at hI
  rw [half_int, half_int] at hI
  rw [lintegral_congr_ae ((strip_good hL hγ hs).mono fun H hH => inner_int (range_le hγ).2 hs hΦ hH)]
  refine Eq.trans hI.symm (lintegral_congr fun H => ?_)
  rw [S06P9.toStrip_ofStrip]

end CriticalFK.P110
