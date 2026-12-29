import CriticalFK.P860Mart
import InteractingSLE.Spec.Exist.StagedLaw2Flow

/-!
# P860: the integral of the root of the largest value of the observable is finite, almost surely
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito QuantumZipper
open scoped NNReal ENNReal

namespace CriticalFK.P860

/-- A weak bound for the tail gives a bound for the mean of the root. -/
theorem lintegral_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : Measurable X)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ lam : ℝ, 0 < lam → P {ω | ENNReal.ofReal lam < X ω} ≤ ENNReal.ofReal (A / lam)) :
    ∫⁻ ω, X ω ^ (1 / 2 : ℝ) ∂P ≤ ENNReal.ofReal (1 + 8 * A) := by
  set E : ℕ → Set Ω := fun j => {ω | ENNReal.ofReal (4 ^ j / 2) < X ω} with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j => measurableSet_lt measurable_const hX
  have hpt : ∀ ω, X ω ^ (1 / 2 : ℝ) ≤ 1 + ∑' j : ℕ, (E j).indicator (fun _ => ENNReal.ofReal (2 ^ (j + 1))) ω := by
    intro ω
    rcases eq_or_ne (X ω) ⊤ with ht | ht
    · have h1 : ∑' j : ℕ, (E j).indicator (fun _ => ENNReal.ofReal (2 ^ (j + 1))) ω = ⊤ := by
        refine top_unique ?_
        rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero (α := ℝ≥0∞))]
        refine ENNReal.tsum_le_tsum fun j => ?_
        have h2 : ω ∈ E j := by show _ < X ω; rw [ht]; exact ENNReal.ofReal_lt_top
        rw [Set.indicator_of_mem h2, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
      rw [h1]; simp
    · obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ X ω = ENNReal.ofReal x := ⟨(X ω).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal ht).symm⟩
      rw [hx, ENNReal.ofReal_rpow_of_nonneg hx0 (by norm_num)]
      rcases le_total x 1 with h1 | h1
      · refine le_trans ?_ le_self_add
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one hx0 h1 (by norm_num))
      · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 4)
        refine le_trans ?_ (le_trans (ENNReal.le_tsum j) le_add_self)
        have h2 : ω ∈ E j := by
          show _ < X ω
          rw [hx]
          have : (0 : ℝ) < 4 ^ j := by positivity
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        rw [Set.indicator_of_mem h2]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sqrt_eq_rpow]
        refine Real.sqrt_le_iff.2 ⟨by positivity, hj2.le.trans (le_of_eq ?_)⟩
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc ∫⁻ ω, X ω ^ (1 / 2 : ℝ) ∂P ≤ ∫⁻ ω, (1 + ∑' j : ℕ, (E j).indicator (fun _ => ENNReal.ofReal (2 ^ (j + 1))) ω) ∂P := lintegral_mono hpt
    _ = 1 + ∑' j : ℕ, ENNReal.ofReal (2 ^ (j + 1)) * P (E j) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_tsum fun j => (measurable_const.indicator (hEm j)).aemeasurable]
        congr 1
        exact tsum_congr fun j => lintegral_indicator_const (hEm j) _
    _ ≤ 1 + ∑' j : ℕ, ENNReal.ofReal (4 * A * (1 / 2) ^ j) := by
        gcongr with j
        calc ENNReal.ofReal (2 ^ (j + 1)) * P (E j) ≤ ENNReal.ofReal (2 ^ (j + 1)) * ENNReal.ofReal (A / (4 ^ j / 2)) := by
              gcongr; exact h _ (by positivity)
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have e : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
              rw [e, pow_succ, one_div, inv_pow]
              field_simp; norm_num; ring
    _ = ENNReal.ofReal (1 + 8 * A) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
          tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
        congr 2; norm_num; ring

/-- Dyadic times. -/
def dy (p : ℕ × ℕ) : ℝ≥0 := (p.2 : ℝ≥0) / 2 ^ p.1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {ρL ρR : Fin 1 → ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

open Classical in
/-- The largest value of the observable at `z` over the dyadic times at which `z` is alive. -/
def Tsup (ρL ρR : Fin 1 → ℝ) (W : ℝ≥0 → Ω → ℝ) (VL VR : Fin 1 → ℝ≥0 → Ω → ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) (z : ℂ) : ℝ≥0∞ :=
  ⨆ p : ℕ × ℕ, if ∃ u, IsForwardSol (rpath (W · ω)) z (dy p) u then ENNReal.ofReal (Np ρL ρR W VL VR B z (dy p) ω) else 0

theorem tail_Tsup (hE : IsIntegratedSLEEvolution 4 (fun _ => 0) (fun _ => 0) ρL ρR P 𝓕 W VL VR B ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) {z : ℂ}
    (hz : 0 < z.im) {lam : ℝ} (hlam : 0 < lam) :
    P {ω | ENNReal.ofReal lam < Tsup ρL ρR W VL VR B ω z} ≤ ENNReal.ofReal (N0 (fun _ => 0) (fun _ => 0) ρL ρR z / lam) := by
  refine measure_le_of_eventually (E := fun M => {ω | ∃ k ≤ 4 ^ M, (∃ v, IsForwardSol (rpath (W · ω)) z (dy (M, k)) v) ∧
    lam ≤ Np ρL ρR W VL VR B z (dy (M, k)) ω}) (Eventually.of_forall fun ω hω => ?_) fun M => ?_
  · obtain ⟨p, hp⟩ := lt_iSup_iff.1 (show ENNReal.ofReal lam < ⨆ p : ℕ × ℕ, _ from hω)
    split_ifs at hp with hal
    · have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le).1 hp
      refine eventually_atTop.2 ⟨max p.1 p.2, fun M hM => ?_⟩
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le ((le_max_left _ _).trans hM)
      have hk : p.2 ≤ M := (le_max_right _ _).trans hM
      have e : dy (M, p.2 * 2 ^ i) = dy p := by
        simp only [dy, hi, pow_add]
        push_cast
        exact mul_div_mul_right _ _ (by positivity)
      refine ⟨p.2 * 2 ^ i, ?_, by rw [e]; exact hal, by rw [e]; exact hlt.le⟩
      calc p.2 * 2 ^ i ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul (hk.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ M := by rw [← mul_pow]; norm_num
    · exact absurd hp (by simp)
  · exact max_bound hE hζ hz (t := fun k => dy (M, k)) (fun a b hab => by simp only [dy]; gcongr) (4 ^ M) hlam

/-- Joint measurability for good drivers. -/
theorem measurable_term (hWc : ∀ ω, Continuous (W · ω)) (hW0 : ∀ ω, W 0 ω = 0) (hWm : ∀ t, Measurable (W t)) (hLm : ∀ i t, Measurable (VL i t))
    (hRm : ∀ i t, Measurable (VR i t)) (_hBm : ∀ t, Measurable (B t)) :
    Measurable fun q : Ω × ℂ => Tsup ρL ρR W VL VR B q.1 q.2 := by
  classical
  have hrc : ∀ ω, Continuous (rpath (W · ω)) := fun ω => (hWc ω).comp continuous_real_toNNReal
  have hr0 : ∀ ω, rpath (W · ω) 0 = 0 := fun ω => by simp [rpath, hW0]
  have hrm : ∀ t, Measurable fun ω => rpath (W · ω) t := fun t => hWm t.toNNReal
  unfold Tsup
  refine Measurable.iSup fun p => ?_
  obtain ⟨hf, hal⟩ := Exist.StagedLaw.measurable_fwdMap_param (α := Ω × ℂ) (W := fun q => rpath (W · q.1)) (fun q => hrc q.1)
    (fun t => (hrm t).comp measurable_fst) (fun q => hr0 q.1) (τ := fun _ => (dy p : ℝ)) measurable_const (fun _ => NNReal.coe_nonneg _)
    (y := fun q => q.2) measurable_snd
  have hL : Measurable fun q : Ω × ℂ => logDerivFwd (rpath (W · q.1)) (dy p) q.2 := by
    obtain ⟨hfs, -⟩ := Exist.StagedLaw.measurable_fwdMap_param (α := (Ω × ℂ) × ℝ) (W := fun q => rpath (W · q.1.1)) (fun q => hrc q.1.1)
      (fun t => (hrm t).comp (measurable_fst.comp measurable_fst)) (fun q => hr0 q.1.1) (τ := fun q => max q.2 0)
      (measurable_snd.max measurable_const) (fun q => le_max_right _ _) (y := fun q => q.1.2) (measurable_snd.comp measurable_fst)
    have h1 : Measurable fun q : (Ω × ℂ) × ℝ => 2 / (fwdMap (rpath (W · q.1.1)) (max q.2 0) q.1.2) ^ 2 := measurable_const.div (hfs.pow_const 2)
    have h2 : StronglyMeasurable fun q : Ω × ℂ => ∫ s in Ioc (0 : ℝ) (dy p), 2 / (fwdMap (rpath (W · q.1)) (max s 0) q.2) ^ 2 :=
      h1.stronglyMeasurable.integral_prod_right'
    have e : (fun q : Ω × ℂ => logDerivFwd (rpath (W · q.1)) (dy p) q.2) =
        fun q : Ω × ℂ => -∫ s in Ioc (0 : ℝ) (dy p), 2 / (fwdMap (rpath (W · q.1)) (max s 0) q.2) ^ 2 := by
      funext q
      unfold logDerivFwd
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [max_eq_left hs.1.le]
    rw [e]; exact h2.measurable.neg
  refine Measurable.ite hal (Measurable.ennreal_ofReal ?_) measurable_const
  have hv : ∀ {V : Fin 1 → ℝ≥0 → Ω → ℝ}, (∀ i t, Measurable (V i t)) → ∀ i,
      Measurable fun q : Ω × ℂ => fwdMap (rpath (W · q.1)) (dy p) q.2 - ((V i (dy p) q.1 - W (dy p) q.1 : ℝ) : ℂ) := fun hV i =>
    hf.sub (Complex.measurable_ofReal.comp (((hV i _).sub (hWm _)).comp measurable_fst))
  have e : (fun q : Ω × ℂ => Np ρL ρR W VL VR B q.2 (dy p) q.1) = fun q : Ω × ℂ =>
      Real.exp (1 / 32 * (logDerivFwd (rpath (W · q.1)) (dy p) q.2).re + 1 / 32 * Real.log (fwdMap (rpath (W · q.1)) (dy p) q.2).im
        + -(1 / 4) * Real.log ‖fwdMap (rpath (W · q.1)) (dy p) q.2‖
        + (∑ i, ρL i * (-(1 / 8) * Real.log ‖fwdMap (rpath (W · q.1)) (dy p) q.2 - ((VL i (dy p) q.1 - W (dy p) q.1 : ℝ) : ℂ)‖))
        + ∑ i, ρR i * (-(1 / 8) * Real.log ‖fwdMap (rpath (W · q.1)) (dy p) q.2 - ((VR i (dy p) q.1 - W (dy p) q.1 : ℝ) : ℂ)‖)) := by
    funext q
    unfold Np obs lobs coordProc
    rw [coordF_coordAt]; rfl
  rw [e]
  refine Real.measurable_exp.comp ((((((Complex.measurable_re.comp hL).const_mul _).add
    ((Real.measurable_log.comp (Complex.measurable_im.comp hf)).const_mul _)).add ((Real.measurable_log.comp hf.norm).const_mul _)).add
    (Finset.measurable_sum _ fun i _ => ((Real.measurable_log.comp (hv hLm i).norm).const_mul _).const_mul _)).add
    (Finset.measurable_sum _ fun i _ => ((Real.measurable_log.comp (hv hRm i).norm).const_mul _).const_mul _))

/-- **The integral is finite.** -/
theorem ae_integral_finite (hE : IsIntegratedSLEEvolution 4 (fun _ => 0) (fun _ => 0) ρL ρR P 𝓕 W VL VR B ζ) (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤)
    (hWm : ∀ t, Measurable (W t)) (hLm : ∀ i t, Measurable (VL i t)) (hRm : ∀ i t, Measurable (VR i t)) (hBm : ∀ t, Measurable (B t))
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) {R : Set ℂ} (hR : MeasurableSet R) (hRH : ∀ z ∈ R, 0 < z.im) {M : ℝ}
    (hN : ∀ z ∈ R, N0 (fun _ => 0) (fun _ => 0) ρL ρR z ≤ M) (hgi : ∫⁻ z in R, g z ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ z in R, g z * Tsup ρL ρR W VL VR B ω z ^ (1 / 2 : ℝ) ≠ ⊤ := by
  have hP : IsProbabilityMeasure P := hE.1.isProbabilityMeasure'
  have hgood : ∀ᵐ ω ∂P, Continuous (W · ω) ∧ W 0 ω = 0 := by
    filter_upwards [hE.2.2.2.2, hζ] with ω hp hζω
    rw [hζω] at hp
    refine ⟨?_, hp.1⟩
    have h1 := hp.2.2.2.1
    rwa [eq_univ_of_forall (s := {t : ℝ≥0 | (t : ℝ≥0∞) < ⊤}) fun t => ENNReal.coe_lt_top, continuousOn_univ] at h1
  obtain ⟨Gc, hGs, hGm, hG0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  set W' : ℝ≥0 → Ω → ℝ := fun t => Gcᶜ.indicator (W t) with hW'
  have heq : ∀ ω ∈ Gcᶜ, ∀ t, W' t ω = W t ω := fun ω hω t => Set.indicator_of_mem hω _
  have hgd : ∀ ω ∈ Gcᶜ, Continuous (W · ω) ∧ W 0 ω = 0 := fun ω hω => by
    by_contra h; exact hω (hGs h)
  have hm := measurable_term (ρL := ρL) (ρR := ρR) (W := W') (VL := VL) (VR := VR) (B := B) (fun ω => by
      by_cases hω : ω ∈ Gcᶜ
      · simp only [heq ω hω]; exact (hgd ω hω).1
      · simp only [hW', Set.indicator_of_notMem hω]; exact continuous_const) (fun ω => by
      by_cases hω : ω ∈ Gcᶜ
      · rw [heq ω hω]; exact (hgd ω hω).2
      · simp only [hW', Set.indicator_of_notMem hω]) (fun t => (hWm t).indicator hGm.compl) hLm hRm hBm
  have hTe : ∀ ω ∈ Gcᶜ, ∀ z, Tsup ρL ρR W' VL VR B ω z = Tsup ρL ρR W VL VR B ω z := fun ω hω z => by
    have e : (fun t => W' t ω) = fun t => W t ω := funext (heq ω hω)
    unfold Tsup Np coordProc
    rw [e]
  have hGae : ∀ᵐ ω ∂P, ω ∈ Gcᶜ := by rw [ae_iff]; simpa using hG0
  have hM0 : ∀ z ∈ R, ∫⁻ ω, Tsup ρL ρR W' VL VR B ω z ^ (1 / 2 : ℝ) ∂P ≤ ENNReal.ofReal (1 + 8 * M) := by
    intro z hz
    refine (lintegral_sqrt_le (A := N0 (fun _ => 0) (fun _ => 0) ρL ρR z) (hm.comp (measurable_id.prodMk measurable_const)) (N0_pos z).le
      fun lam hlam => ?_).trans (ENNReal.ofReal_le_ofReal (by linarith [hN z hz]))
    refine le_trans (measure_mono_ae ?_) (tail_Tsup hE hζ (hRH z hz) hlam)
    filter_upwards [hGae] with ω hω h
    show _ < Tsup ρL ρR W VL VR B ω z
    rw [← hTe ω hω]; exact h
  have hjoint : Measurable fun q : Ω × ℂ => g q.2 * Tsup ρL ρR W' VL VR B q.1 q.2 ^ (1 / 2 : ℝ) :=
    (hg.comp measurable_snd).mul (hm.pow_const _)
  have hfin : ∫⁻ ω, (∫⁻ z in R, g z * Tsup ρL ρR W' VL VR B ω z ^ (1 / 2 : ℝ)) ∂P ≠ ⊤ := by
    rw [lintegral_lintegral_swap (μ := P) (ν := volume.restrict R) (f := fun ω z => g z * Tsup ρL ρR W' VL VR B ω z ^ (1 / 2 : ℝ))
      hjoint.aemeasurable]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hgi (ENNReal.ofReal_ne_top (r := 1 + 8 * M))) ?_
    rw [← lintegral_mul_const _ hg]
    refine setLIntegral_mono' hR fun z hz => ?_
    have hmz : Measurable fun ω => Tsup ρL ρR W' VL VR B ω z := hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ (hmz.pow_const _)]
    gcongr
    exact hM0 z hz
  have hmo : Measurable fun ω : Ω => ∫⁻ z in R, g z * Tsup ρL ρR W' VL VR B ω z ^ (1 / 2 : ℝ) := hjoint.lintegral_prod_right'
  filter_upwards [ae_lt_top hmo hfin, hGae] with ω h1 h2
  simp only [hTe ω h2] at h1
  exact h1.ne

/-- The value at a real time is at most the supremum. -/
theorem le_Tsup {ω : Ω} (hp : IsIntegratedSLEPath 4 (fun _ => 0) (fun _ => 0) ρL ρR (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (B · ω) ⊤)
    (hb : Continuous (B · ω)) {z : ℂ} (hz : 0 < z.im) {s : ℝ≥0} (hs : ∃ u, IsForwardSol (rpath (W · ω)) z s u) :
    ENNReal.ofReal (Np ρL ρR W VL VR B z s ω) ≤ Tsup ρL ρR W VL VR B ω z := by
  classical
  have hc := continuousOn_coordAt hp (T := s) ENNReal.coe_lt_top hz hs hb
  set d : ℕ → ℝ≥0 := fun M => dy (M, ⌊(s : ℝ≥0) * 2 ^ M⌋₊) with hd
  have hdle : ∀ M, d M ≤ s := fun M => by
    simp only [hd, dy]
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (zero_le)
  have hdlim : Tendsto d atTop (𝓝 s) := by
    have h1 : Tendsto (fun M : ℕ => s - (1 / 2 : ℝ≥0) ^ M) atTop (𝓝 (s - 0)) :=
      tendsto_const_nhds.sub (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by rw [← NNReal.coe_lt_coe]; norm_num))
    rw [tsub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun M => ?_) hdle
    show s - (1 / 2 : ℝ≥0) ^ M ≤ d M
    rw [tsub_le_iff_right]
    simp only [hd, dy]
    have h2 : s * 2 ^ M ≤ (⌊(s : ℝ≥0) * 2 ^ M⌋₊ : ℝ≥0) + 1 := (Nat.lt_floor_add_one _).le
    rw [one_div, inv_pow, ← one_div, ← add_div, le_div_iff₀ (by positivity)]
    exact h2
  have hN : Tendsto (fun M => Np ρL ρR W VL VR B z (d M) ω) atTop (𝓝 (Np ρL ρR W VL VR B z s ω)) := by
    have h1 : Tendsto d atTop (𝓝[Iic s] s) := tendsto_nhdsWithin_iff.2 ⟨hdlim, Eventually.of_forall hdle⟩
    have h2 : Tendsto (fun M => ((coordAt 4 z (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (B · ω) (d M), B (d M) ω) : Coord 1 1 × ℝ)) atTop
        (𝓝 (coordAt 4 z (W · ω) (fun i t => VL i t ω) (fun i t => VR i t ω) (B · ω) s, B s ω)) :=
      ((hc s (mem_Iic.2 le_rfl)).tendsto.comp h1).prodMk_nhds ((hb.tendsto s).comp hdlim)
    have h3 := (contDiffAt_obs ρL ρR (n := 1) (mem_obsRegion_coordAt (κ := 4) hp (T := s) ENNReal.coe_lt_top hz hs le_rfl)).continuousAt
    exact h3.tendsto.comp h2
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hN) fun M => ?_
  have hal : ∃ u, IsForwardSol (rpath (W · ω)) z (d M) u := by
    obtain ⟨u, hu⟩ := hs
    have h1 : ((d M : ℝ≥0) : ℝ) ≤ s := by exact_mod_cast hdle M
    exact ⟨u, hu.1.mono (Icc_subset_Icc le_rfl h1), fun t ht => hu.2 t ⟨ht.1, ht.2.trans h1⟩⟩
  refine le_trans (le_of_eq ?_) (le_iSup _ (M, ⌊(s : ℝ≥0) * 2 ^ M⌋₊))
  rw [if_pos hal]; rfl

end CriticalFK.P860
