import CriticalFK.P98Bands
import CriticalFK.P98Pin
import CriticalFK.S04Statements3

/-! P98: Lemma 4.2 (Whitney cells) for one band of the free field on the half-plane: a small moment, and
no mass near the real line, uniformly in the parameter. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98

theorem rpow_one_add {p s : ℝ} (hp : 0 ≤ p) (hps : p ≤ s) (y : ℝ≥0∞) : y ^ p ≤ 1 + y ^ s := by
  rcases le_total y 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h hps).trans le_add_self

/-- A moment of double order and a small probability give a small moment. -/
theorem small_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : Measurable X) {q : ℝ} (hq : 0 < q) {C ε δ : ℝ≥0∞} (hC : ∫⁻ ω, X ω ^ (2 * q) ∂P ≤ C)
    (hδ : P {ω | ε < X ω} ≤ δ) : ∫⁻ ω, X ω ^ q ∂P ≤ ε ^ q + δ ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ) := by
  have hS : MeasurableSet {ω | ε < X ω} := measurableSet_lt measurable_const hX
  have h1 : ∀ ω, X ω ^ q ≤ ε ^ q + {ω | ε < X ω}.indicator (1 : Ω → ℝ≥0∞) ω * X ω ^ q := fun ω => by
    by_cases h : ε < X ω
    · rw [indicator_of_mem (show ω ∈ {ω | ε < X ω} from h), Pi.one_apply, one_mul]; exact le_add_self
    · exact (ENNReal.rpow_le_rpow (not_lt.1 h) hq.le).trans le_self_add
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (f := {ω | ε < X ω}.indicator (1 : Ω → ℝ≥0∞)) (g := fun ω => X ω ^ q)
    (measurable_one.indicator hS).aemeasurable (hX.pow_const q).aemeasurable
  have e1 : ∫⁻ ω, {ω | ε < X ω}.indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) ∂P = P {ω | ε < X ω} := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ {ω | ε < X ω}
    · rw [indicator_of_mem h, Pi.one_apply, ENNReal.one_rpow]
    · rw [indicator_of_notMem h, ENNReal.zero_rpow_of_pos two_pos]
  have e2 : ∫⁻ ω, (X ω ^ q) ^ (2 : ℝ) ∂P = ∫⁻ ω, X ω ^ (2 * q) ∂P :=
    lintegral_congr fun ω => by rw [← ENNReal.rpow_mul, mul_comm]
  rw [e1, e2] at h2
  calc ∫⁻ ω, X ω ^ q ∂P ≤ ∫⁻ ω, (ε ^ q + {ω | ε < X ω}.indicator (1 : Ω → ℝ≥0∞) ω * X ω ^ q) ∂P := lintegral_mono h1
    _ = ε ^ q + ∫⁻ ω, {ω | ε < X ω}.indicator (1 : Ω → ℝ≥0∞) ω * X ω ^ q ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
        gcongr
        exact h2.trans (mul_le_mul' (ENNReal.rpow_le_rpow hδ (by norm_num)) (ENNReal.rpow_le_rpow hC (by norm_num)))

/-! ## Geometry -/

/-- The band seen at four times the scale. -/
def quad (θ : ℝ) : Set ℂ := S03A6B.dil (1 / 4) ⁻¹' (S04C1.bd ℂ (-4) ∩ flat θ ∩ points hWin)

theorem quad_bound {θ : ℝ} {z : ℂ} (hz : z ∈ quad θ) : 0 < z.im ∧ ‖z‖ ≤ 1 / 2 ∧ z.im ≤ θ * ‖z‖ := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  have hn : ‖S03A6B.dil (1 / 4) z‖ = 1 / 4 * ‖z‖ := S03A6B.norm_dil (by norm_num) z
  have hi : (S03A6B.dil (1 / 4) z).im = 1 / 4 * z.im := by rw [S03A6B.dil, Complex.im_ofReal_mul]
  have h4 : ‖S03A6B.dil (1 / 4) z‖ ≤ Real.exp (-4 + 1) := h1.2
  have h5 : (S03A6B.dil (1 / 4) z).im ≤ θ * ‖S03A6B.dil (1 / 4) z‖ := h2
  have h6 : 0 < (S03A6B.dil (1 / 4) z).im := S03F1.mem_half.1 h3
  rw [hn] at h4 h5
  rw [hi] at h5 h6
  refine ⟨by linarith, ?_, by nlinarith⟩
  have h7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h8 : Real.exp (-4 + 1) * (Real.exp 1 * Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  have h9 : (8 : ℝ) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith [mul_le_mul h7 h7 (by norm_num) (by positivity)]
  have h11 := mul_le_mul_of_nonneg_left h9 (Real.exp_pos (-4 + 1)).le
  rw [h8] at h11
  have h12 : Real.exp (-4 + 1) ≤ 1 / 8 := (le_div_iff₀ (by norm_num)).2 h11
  have h13 : 1 / 4 * ‖z‖ ≤ 1 / 8 := h4.trans h12
  clear h4 h8 h9 h11 h12
  linarith

theorem quad_slab (θ : ℝ) : quad θ ⊆ S04.slab (-1 / 2) (1 / 2) := by
  intro z hz
  obtain ⟨h1, h2, -⟩ := quad_bound hz
  have h3 := abs_le.1 (Complex.abs_re_le_norm z)
  have h4 := Complex.im_le_norm z
  exact ⟨by linarith, by linarith, h1.le, by linarith [Real.pi_gt_three]⟩

theorem quad_layer (N : ℕ) : quad ((2 : ℝ) ^ (-(N : ℤ))) ⊆ S04.boundaryLayer N := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := quad_bound hz
  have h4 : z.im ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
    nlinarith [norm_nonneg z]
  have h5 : z.im ≤ 1 := h4.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one h1 h5 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have ep : ∀ k : ℕ, (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hnN : N ≤ n := by
    by_contra hc
    have h6 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (n + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [ep] at h4
    linarith
  have hre : z.re < 1 / 2 := by
    have h6 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h6
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg z, mul_pos h1 h1]
  have hre' : -(1 / 2) ≤ z.re := by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have hy : 0 ≤ (z.re + 1 / 2) * 2 ^ n := mul_nonneg (by linarith) hp.le
  have hpi : (2 : ℝ) ^ (-(n : ℤ)) = (2 ^ n)⁻¹ := by rw [zpow_neg, zpow_natCast]
  refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hnN, mem_iUnion.2 ⟨⌊(z.re + 1 / 2) * 2 ^ n⌋₊, mem_iUnion.2 ⟨?_, ?_, ?_, ?_, ?_⟩⟩⟩⟩
  · rw [Nat.floor_lt hy]; push_cast; nlinarith
  · have h7 := Nat.floor_le hy
    rw [hpi, ← sub_nonneg]
    have : (z.re + 1 / 2) - (⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) * (2 ^ n)⁻¹ =
      ((z.re + 1 / 2) * 2 ^ n - ⌊(z.re + 1 / 2) * 2 ^ n⌋₊) * (2 ^ n)⁻¹ := by field_simp
    have h8 : 0 ≤ ((z.re + 1 / 2) * 2 ^ n - ⌊(z.re + 1 / 2) * 2 ^ n⌋₊) * (2 ^ n)⁻¹ :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · have h7 := (Nat.lt_floor_add_one ((z.re + 1 / 2) * 2 ^ n)).le
    rw [hpi, ← sub_nonneg]
    have : ((⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) + 1) * (2 ^ n)⁻¹ - (z.re + 1 / 2) =
      ((⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) + 1 - (z.re + 1 / 2) * 2 ^ n) * (2 ^ n)⁻¹ := by field_simp
    have h8 : 0 ≤ ((⌊(z.re + 1 / 2) * 2 ^ n⌋₊ : ℝ) + 1 - (z.re + 1 / 2) * 2 ^ n) * (2 ^ n)⁻¹ :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  · rw [ep]; exact hn1.le
  · rw [ep]; exact hn2

theorem measurableSet_layer (N : ℕ) : MeasurableSet (S04.boundaryLayer N) := by
  unfold S04.boundaryLayer S04.whitneyCell
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_
  exact (measurableSet_le measurable_const Complex.measurable_re).inter ((measurableSet_le Complex.measurable_re measurable_const).inter
    ((measurableSet_le measurable_const Complex.measurable_im).inter (measurableSet_le Complex.measurable_im measurable_const)))

theorem measurableSet_slab (a b : ℝ) : MeasurableSet (S04.slab a b) :=
  (measurableSet_le measurable_const Complex.measurable_re).inter ((measurableSet_le Complex.measurable_re measurable_const).inter
    ((measurableSet_le measurable_const Complex.measurable_im).inter (measurableSet_le Complex.measurable_im measurable_const)))

/-! ## Transfer from the pinned plane field -/

theorem measurable_mass (γ : ℝ) {S : Set ℂ} (hS : MeasurableSet S) : Measurable fun h : HField => S01.normalizedChaos γ h S :=
  ((Measure.measurable_coe hS).comp (S03A2M.area_borel γ hWin).1).const_mul _

theorem free_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {θ : ℝ} {S : Set ℂ} (h : quad θ ⊆ S) :
    ∀ᵐ Y ∂freeLaw, S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ) ≤
      S01.normalizedChaos γ (S03F1.comp hWin (S03A6B.dil (1 / 4)) Y) S := by
  filter_upwards [free_area_good hγ] with Y hY
  refine mul_le_mul_right ?_ _
  show qArea γ Y _ ≤ qArea γ _ S
  rw [area_points]
  exact (comp_ge hγ (by norm_num) (by norm_num) hY (((meas_bd ℂ _).inter (measurableSet_flat θ)).inter
    hWin.isOpen.measurableSet) inter_subset_right).trans (measure_mono h)

theorem free_int_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {θ : ℝ} {S : Set ℂ} (hS : MeasurableSet S) (h : quad θ ⊆ S)
    {G : ℝ≥0∞ → ℝ≥0∞} (hG : Monotone G) (hGm : Measurable G) :
    ∫⁻ Y, G (S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ)) ∂freeLaw ≤
      ∫⁻ k, G (S04.halfAreaBelow γ k S) ∂S04.pinnedLaw := by
  have hm : Measurable fun h : HField => G (S01.normalizedChaos γ h S) := hGm.comp (measurable_mass γ hS)
  have hc : Measurable (S03F1.comp hWin (S03A6B.dil (1 / 4)) : HField → HField) :=
    S03F1.measurable_comp (S03A6B.conf_half (by norm_num))
  calc _ ≤ ∫⁻ Y, G (S01.normalizedChaos γ (S03F1.comp hWin (S03A6B.dil (1 / 4)) Y) S) ∂freeLaw :=
        lintegral_mono_ae ((free_le hγ h).mono fun Y hY => hG hY)
    _ = ∫⁻ k, G (S01.normalizedChaos γ k S) ∂S04.pinnedLaw.map (restrictField hWin) := by
        rw [pinned_quarter, lintegral_map hm hc]
    _ = _ := lintegral_map hm (Lib.N2_3R.measurable_restrictField le_top)

instance : IsProbabilityMeasure freeLaw := (S03S2.free_pinned .half S03F1.semi_pin.1).1.prob

theorem free_prob_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {θ : ℝ} {S : Set ℂ} (hS : MeasurableSet S) (h : quad θ ⊆ S)
    (ε : ℝ≥0∞) : freeLaw {Y | ε < S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ)} ≤
      S04.pinnedLaw {k | ε < S04.halfAreaBelow γ k S} := by
  have hm : Measurable fun k : PlaneField => S04.halfAreaBelow γ k S :=
    (measurable_mass γ hS).comp (Lib.N2_3R.measurable_restrictField le_top)
  have h1 := free_int_le hγ hS h (G := (Ioi ε).indicator 1)
    (fun a b hab => by
      by_cases ha : a ∈ Ioi ε
      · rw [indicator_of_mem ha, indicator_of_mem (show b ∈ Ioi ε from lt_of_lt_of_le ha hab)]; rfl
      · rw [indicator_of_notMem ha]; exact bot_le)
    (measurable_one.indicator measurableSet_Ioi)
  rwa [show (fun Y : HField => (Ioi ε).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ))) =
      {Y : HField | ε < S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ)}.indicator 1 from rfl,
    show (fun k : PlaneField => (Ioi ε).indicator (1 : ℝ≥0∞ → ℝ≥0∞) (S04.halfAreaBelow γ k S)) =
      {k : PlaneField | ε < S04.halfAreaBelow γ k S}.indicator 1 from rfl,
    lintegral_indicator_one (measurableSet_lt measurable_const (measurable_mass γ ((meas_bd ℂ _).inter (measurableSet_flat θ)))),
    lintegral_indicator_one (measurableSet_lt measurable_const hm)] at h1

theorem sub_mem {γ : ℝ} (h : S04.Subcritical γ) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg _).trans_lt h.1, h.2⟩

theorem free_area (hW : S04.U4_2_whitney) : ∃ q γ₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ S04.Subcritical γ₀ ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ θ, ∫⁻ Y, S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ) ^ q ∂freeLaw ≤ C) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ θ : ℝ, 0 < θ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ Y, S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ) ^ q ∂freeLaw ≤ η := by
  obtain ⟨p, γ₀, -, hγ₀, -, -, hl, ⟨q₀, hq₀, C, hC, hm⟩, -⟩ := hW
  have hmem : ∀ γ ∈ Ioo γ₀ 2, γ ∈ Ioo (0 : ℝ) 2 := fun γ h => ⟨(sub_mem hγ₀).1.trans h.1, h.2⟩
  let q : ℝ := min q₀ 1 / 2
  have hq : 0 < q := half_pos (lt_min hq₀ one_pos)
  have hq2 : 2 * q ≤ q₀ := by have := min_le_left q₀ 1; show 2 * (min q₀ 1 / 2) ≤ q₀; linarith
  have hq1 : q ≤ 1 := by have := min_le_right q₀ 1; show min q₀ 1 / 2 ≤ 1; linarith
  have hmom : ∀ s : ℝ, 0 < s → s ≤ q₀ → ∀ γ ∈ Ioo γ₀ 2, ∀ θ,
      ∫⁻ Y, S01.normalizedChaos γ Y (S04C1.bd ℂ (-4) ∩ flat θ) ^ s ∂freeLaw ≤ 1 + C := fun s hs hsq γ hγ θ => by
    refine (free_int_le (hmem γ hγ) (measurableSet_slab _ _) (quad_slab θ) (ENNReal.monotone_rpow_of_nonneg hs.le)
      (measurable_id.pow_const s)).trans ?_
    have hP : IsProbabilityMeasure S04.pinnedLaw := pinned_gauss.prob
    refine (lintegral_mono fun k => rpow_one_add hs.le hsq _).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact add_le_add_right (hm γ hγ) 1
  have hCt : 1 + C < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hC⟩
  refine ⟨q, γ₀, hq, hq1, hγ₀, ⟨1 + C, hCt, hmom q hq (by linarith)⟩, fun η hη => ?_⟩
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t ^ q + ENNReal.ofReal t ^ (1 / 2 : ℝ) * (1 + C) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ENNReal.ofReal_zero] at this
    have h1 : ∀ s : ℝ, 0 < s → Tendsto (fun t : ℝ => ENNReal.ofReal t ^ s) (𝓝[>] 0) (𝓝 0) := fun s hs => by
      have := (ENNReal.continuous_rpow_const (y := s)).tendsto 0 |>.comp h0
      rwa [ENNReal.zero_rpow_of_pos hs] at this
    have h2 := (h1 q hq).add (ENNReal.Tendsto.mul_const (h1 (1 / 2) (by norm_num))
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hCt.ne).ne))
    rwa [zero_mul, add_zero] at h2
  obtain ⟨t, ht1, ht0⟩ := ((ht.eventually (ge_mem_nhds hη)).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  obtain ⟨N, hN⟩ := hl t t ht0 ht0
  refine ⟨(2 : ℝ) ^ (-(N : ℤ)), by positivity, fun γ hγ => ?_⟩
  refine (small_moment (measurable_mass γ ((meas_bd ℂ _).inter (measurableSet_flat _))) hq (hmom _ (by linarith) hq2 γ hγ _)
    ((free_prob_le (hmem γ hγ) (measurableSet_layer N) (quad_layer N) (ENNReal.ofReal t)).trans (hN N le_rfl γ hγ))).trans ht1

end CriticalFK.P98
