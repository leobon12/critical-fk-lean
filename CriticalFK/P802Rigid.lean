import CriticalFK.P25Contain

/-! P802: rigidity on an event of the smaller record with a localized approach bound. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P802
open P25
open Disc
universe u
variable {Ω : Type u} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gB gC : Ω → DistOn upperHalfPlaneOpens} {B C : Ω → Set ℂ}
  {vB vC : Ω → ℂ → ℝ}

theorem good_part_local {F : Ω → ℝ} (hF : Integrable F P) {G S : Set Ω} (hG : MeasurableSet G)
    (hS : MeasurableSet S) (h0 : ∫ ω in G, F ω ∂P = 0) (hp : ∀ᵐ ω ∂P, ω ∈ G ∩ S → 0 ≤ F ω)
    {c : ℝ} (hc : ∀ ω, |F ω| ≤ c) (c0 : 0 ≤ c) :
    ∫⁻ ω, (G ∩ S).indicator (fun ω => ENNReal.ofReal (F ω)) ω ∂P ≤ ENNReal.ofReal c * P (G \ S) := by
  rw [lintegral_indicator (hG.inter hS), ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn
    ((ae_restrict_iff' (hG.inter hS)).2 hp)]
  have h1 := integral_inter_add_sdiff (μ := P) hS (hF.integrableOn (s := G))
  have h2 : ‖∫ ω in G \ S, F ω ∂P‖ ≤ c * P.real (G \ S) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ => hc ω
  rw [h0] at h1
  have h3 : ∫ ω in G ∩ S, F ω ∂P ≤ c * P.real (G \ S) := by
    have := neg_abs_le (∫ ω in G \ S, F ω ∂P)
    rw [Real.norm_eq_abs] at h2; linarith
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_mul c0]
  rw [ofReal_measureReal]

theorem extreme_local (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hB : LSet 𝒢 P h B gB vB)
    (hC : LSet 𝒥 P h C gC vC) (hJ : 𝒢 ≤ 𝒥) (hBC : ∀ ω, B ω ⊆ C ω) {z : ℂ}
    {G : Set Ω} (hG : MeasurableSet[𝒢] G)
    {s C0 : ℝ} (hs : 0 < s)
    (hP : ∀ᶠ n in atTop, P (G \ {ω | Fr (2 * dn n) (C ω) z}) ≤
      ENNReal.ofReal (C0 * (2 * dn n) ^ s))
    {σ L : ℝ} (hσ : σ * σ = 1) (hL : 0 < L)
    (hv : ∀ᵐ ω ∂P, ω ∈ G → z ∈ H \ C ω →
      0 ≤ σ * (vB ω z - vC ω z) ∧ σ * (vB ω z - vC ω z) ≤ L) :
    ∀ᵐ ω ∂P, ω ∈ G → z ∈ H \ C ω →
      vC ω z = vB ω z ∧ ∀ᶠ n in atTop, rd (dn n) (dn_pos n) (B ω) (C ω) z = 0 := by
  have hc1 := c1_pos
  obtain ⟨l, hl0, hls, hlL⟩ : ∃ l : ℝ, 0 < l ∧ l ^ 2 * c1 ≤ s ∧ l * L ≤ 1 := by
    refine ⟨min (Real.sqrt (s / c1)) L⁻¹,
      lt_min (Real.sqrt_pos.2 (by positivity)) (inv_pos.2 hL), ?_, ?_⟩
    · have h1 : (min (Real.sqrt (s / c1)) L⁻¹) ^ 2 ≤ s / c1 := by
        exact (pow_le_pow_left₀ (le_min (Real.sqrt_nonneg _) (inv_pos.2 hL).le)
          (min_le_left _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
      calc _ ≤ s / c1 * c1 := mul_le_mul_of_nonneg_right h1 hc1.le
        _ = s := by field_simp
    · calc _ ≤ L⁻¹ * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
        _ = 1 := by field_simp
  have hσa : |σ| = 1 := by
    have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
    nlinarith [abs_nonneg σ]
  have hptB : ∀ {δ : ℝ} (hδ : 0 < δ), Measurable[𝒢] fun ω => pt δ hδ (gB ω) z := fun hδ =>
    (condGauss_bump hB.le hB.meas hB.rel hB.gm hB.cond hδ z).meanM
  set S : ℕ → Set Ω := fun n => {ω | Fr (2 * dn n) (C ω) z} with hSd
  have hS : ∀ n, MeasurableSet (S n) := fun n =>
    hC.le _ (measurableSet_FrAt hC.meas (fun ω => (hC.rel ω).1) _ z)
  set D : ℕ → Ω → ℝ := fun n ω => rd (dn n) (dn_pos n) (B ω) (C ω) z with hD
  set X : ℕ → Ω → ℝ := fun n ω => pt (dn n) (dn_pos n) (gC ω) z - pt (dn n) (dn_pos n) (gB ω) z with hXd
  set F : ℕ → Ω → ℝ := fun n ω => Real.exp (l ^ 2 * D n ω / 2) * Real.cos (l * X n ω) -
    σ * (Real.exp (l ^ 2 * D n ω / 2) * Real.sin (l * X n ω)) - 1 with hF
  set M : ℕ → ℝ := fun n => c1 * (Real.log ((‖z‖ + dn n) / dn n) + 8) with hM
  have hDM : ∀ n ω, D n ω ≤ M n := fun n ω => by
    rw [hD]; simp only; rw [rd_eq]
    linarith [vn_le (dn_pos n) (hB.rel ω).2 z, vn_nonneg (dn_pos n) (hC.rel ω).2 z]
  have hD0 : ∀ n ω, 0 ≤ D n ω := fun n ω => by
    rw [hD]; simp only; rw [rd_eq]
    linarith [vn_mono (dn_pos n) (hB.rel ω).2 (hC.rel ω).2 (hBC ω) z]
  have hX : ∀ n, Measurable fun ω => h ω (bumpTestH (dn n) (dn_pos n) z) / (dn n ^ 2 * bumpMass) :=
    fun n => ((measurable_distOn_apply _).comp hh.measurable).div_const _
  have hk := fun n => key_cos (hX n) (condGauss_bump hB.le hB.meas hB.rel hB.gm hB.cond (dn_pos n) z)
    (condGauss_bump hC.le hC.meas hC.rel hC.gm hC.cond (dn_pos n) z) hJ (M := M n)
    (fun ω => vn_le (dn_pos n) (hB.rel ω).2 z) hG l
  have eD : ∀ n ω, D n ω = covJ (dn n) (dn_pos n) (B ω) z z / (dn n ^ 2 * bumpMass) ^ 2 -
      covJ (dn n) (dn_pos n) (C ω) z z / (dn n ^ 2 * bumpMass) ^ 2 := fun n ω => rd_eq _ _ _ _ _
  have hXm : ∀ n, Measurable (X n) := fun n =>
    ((condGauss_bump hC.le hC.meas hC.rel hC.gm hC.cond (dn_pos n) z).meanM.mono hC.le le_rfl).sub
      ((hptB (dn_pos n)).mono hB.le le_rfl)
  have i0 : ∀ n, Integrable (fun ω => Real.exp (l ^ 2 * D n ω / 2)) P := fun n => by
    simp only [eD]; exact (hk n).1
  have i1 : ∀ n, Integrable (fun ω => Real.exp (l ^ 2 * D n ω / 2) * Real.cos (l * X n ω)) P :=
    fun n => (i0 n).mul_bdd (c := 1)
      (Real.measurable_cos.comp ((hXm n).const_mul l)).aestronglyMeasurable
      (Eventually.of_forall fun ω => Real.abs_cos_le_one _)
  have i2 : ∀ n, Integrable (fun ω => Real.exp (l ^ 2 * D n ω / 2) * Real.sin (l * X n ω)) P :=
    fun n => (i0 n).mul_bdd (c := 1)
      (Real.measurable_sin.comp ((hXm n).const_mul l)).aestronglyMeasurable
      (Eventually.of_forall fun ω => Real.abs_sin_le_one _)
  have i3 : ∀ n, Integrable (F n) P := fun n =>
    ((i1 n).sub ((i2 n).const_mul σ)).sub (integrable_const 1)
  have hF0 : ∀ n, ∫ ω in G, F n ω ∂P = 0 := fun n => by
    have a1 : ∫ ω in G, Real.exp (l ^ 2 * D n ω / 2) * Real.cos (l * X n ω) ∂P = P.real G := by
      simp only [eD]; exact (hk n).2.1
    have a2 : ∫ ω in G, Real.exp (l ^ 2 * D n ω / 2) * Real.sin (l * X n ω) ∂P = 0 := by
      simp only [eD]; exact (hk n).2.2
    have a3 : Integrable (fun ω => Real.exp (l ^ 2 * D n ω / 2) * Real.cos (l * X n ω) -
      σ * (Real.exp (l ^ 2 * D n ω / 2) * Real.sin (l * X n ω))) P :=
        (i1 n).sub ((i2 n).const_mul σ)
    simp only [hF]
    rw [integral_sub a3.integrableOn (integrable_const 1).integrableOn,
      integral_sub (i1 n).integrableOn ((i2 n).const_mul σ).integrableOn, integral_const_mul, a1, a2]
    simp
  have hFb : ∀ n ω, |F n ω| ≤ 3 * Real.exp (l ^ 2 * M n / 2) := fun n ω => by
    have e1 : Real.exp (l ^ 2 * D n ω / 2) ≤ Real.exp (l ^ 2 * M n / 2) := Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_left (hDM n ω) (sq_nonneg l); linarith)
    have e2 : 1 ≤ Real.exp (l ^ 2 * D n ω / 2) := Real.one_le_exp (by
      have := hD0 n ω; positivity)
    have e0 := Real.exp_pos (l ^ 2 * D n ω / 2)
    have c := abs_le.1 (Real.abs_cos_le_one (l * X n ω))
    have t : |σ * Real.sin (l * X n ω)| ≤ 1 := by
      rw [abs_mul, hσa, one_mul]; exact Real.abs_sin_le_one _
    have t' := abs_le.1 t
    have e3 : F n ω = Real.exp (l ^ 2 * D n ω / 2) * (Real.cos (l * X n ω) -
      σ * Real.sin (l * X n ω)) - 1 := by simp only [hF]; ring
    rw [e3, abs_le]
    constructor <;> nlinarith
  -- the values at a good point
  have hval : ∀ᵐ ω ∂P, ω ∈ G → z ∈ H \ C ω → ∀ n, ω ∈ S n → F n ω =
      Real.exp (l ^ 2 * D n ω / 2) * (Real.cos (l * (σ * (vB ω z - vC ω z))) +
        Real.sin (l * (σ * (vB ω z - vC ω z)))) - 1 := by
    filter_upwards [hB.harm, hB.eq, hC.harm, hC.eq] with ω b1 b2 c1 c2 hω hz n hn
    have hn' : Fr (2 * dn n) (B ω) z := ⟨hn.1, hn.2.mono_left (hBC ω)⟩
    have k1 := pt_eq (hC.rel ω).2 c1 c2 (dn_pos n) hn
    have k2 := pt_eq (hB.rel ω).2 b1 b2 (dn_pos n) hn'
    have e : X n ω = -(σ * (σ * (vB ω z - vC ω z))) := by
      rw [← mul_assoc, hσ, one_mul]; simp only [hXd]; rw [k1, k2]; ring
    have hs2 : σ = 1 ∨ σ = -1 := by
      have : (σ - 1) * (σ + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    simp only [hF]; rw [e]
    generalize σ * (vB ω z - vC ω z) = t
    rcases hs2 with h | h
    · rw [h, one_mul, mul_neg, Real.cos_neg, Real.sin_neg]; ring
    · rw [h, neg_one_mul, neg_neg]; ring
  have hq : ∀ᵐ ω ∂P, ω ∈ G → z ∈ H \ C ω → 1 + l * (σ * (vB ω z - vC ω z)) / 4 ≤
      Real.cos (l * (σ * (vB ω z - vC ω z))) + Real.sin (l * (σ * (vB ω z - vC ω z))) := by
    filter_upwards [hv] with ω h1 hG hz
    exact trig (mul_nonneg hl0.le (h1 hG hz).1) ((mul_le_mul_of_nonneg_left (h1 hG hz).2 hl0.le).trans hlL)
  have hSz : ∀ n, ∀ ω ∈ S n, z ∈ H \ C ω := fun n ω h =>
    Fr.sub (dn_pos n) h (mem_closedBall_self (dn_pos n).le)
  set Q : ℕ → Ω → ℝ≥0∞ := fun n => (G ∩ S n).indicator fun ω => ENNReal.ofReal (F n ω) with hQ
  have hQb : ∀ᶠ n in atTop, ∫⁻ ω, Q n ω ∂P ≤ ENNReal.ofReal (3 * Real.exp (l ^ 2 * M n / 2)) *
      ENNReal.ofReal (C0 * (2 * dn n) ^ s) := by
    filter_upwards [hP] with n hn
    refine (good_part_local (i3 n) (hB.le _ hG) (hS n) (hF0 n) ?_ (hFb n) (by positivity)).trans
      (mul_le_mul_right hn _)
    filter_upwards [hval, hq, hv] with ω h1 h2 h3 h
    have hz := hSz n ω h.2
    rw [h1 h.1 hz n h.2]
    have e2 : 1 ≤ Real.exp (l ^ 2 * D n ω / 2) := Real.one_le_exp (by
      have := hD0 n ω; positivity)
    have := h2 h.1 hz
    have h4 := mul_nonneg hl0.le (h3 h.1 hz).1
    nlinarith
  have hQm : ∀ n, Measurable (Q n) := fun n => by
    refine Measurable.indicator ?_ ((hB.le _ hG).inter (hS n))
    have mD : Measurable (D n) := by
      have := ((condGauss_bump hB.le hB.meas hB.rel hB.gm hB.cond (dn_pos n) z).varM.mono hB.le
        le_rfl).sub ((condGauss_bump hC.le hC.meas hC.rel hC.gm hC.cond (dn_pos n) z).varM.mono
          hC.le le_rfl)
      exact (congrArg Measurable (funext fun ω => (eD n ω).symm)).mp this
    have mX := hXm n
    have : Measurable (F n) := by simp only [hF]; fun_prop
    exact ENNReal.measurable_ofReal.comp this
  have hlim0 : ∫⁻ ω, liminf (fun n => Q n ω) atTop ∂P = 0 := by
    refine le_zero_iff.1 ((lintegral_liminf_le hQm).trans ?_)
    have := (lim_err (C0 := C0) hs hls z).liminf_eq
    rw [← this]
    exact liminf_le_liminf hQb (by isBoundedDefault) (by isBoundedDefault)
  have hae := (lintegral_eq_zero_iff (Measurable.liminf hQm)).1 hlim0
  filter_upwards [hae, hval, hq, hv, hC.cells, hB.cells] with ω k1 k2 k3 k4 k5 k6 hωG hz
  have hzB : z ∈ H \ B ω := ⟨hz.1, fun h => hz.2 (hBC ω h)⟩
  obtain ⟨φ, f, hV⟩ := cell_of (hC.rel ω).2 hz (k5 z hz)
  obtain ⟨φ', f', hV'⟩ := cell_of (hB.rel ω).2 hzB (k6 z hzB)
  set D0 := Real.log (cr φ' z) - Real.log (cr φ z) with hD0d
  have hDe : ∀ᶠ n in atTop, D n ω = D0 := by
    filter_upwards [dn_lim.eventually (vn_H (hC.rel ω).2 hV),
      dn_lim.eventually (vn_H (hB.rel ω).2 hV')] with n h1 h2
    have := h1 (dn_pos n); have := h2 (dn_pos n)
    simp only [hD]; rw [rd_eq, hD0d]; linarith
  have hSe : ∀ᶠ n in atTop, ω ∈ S n := dn_lim.eventually (eventually_Fr (hC.rel ω).2 hz)
  set t := l * (σ * (vB ω z - vC ω z)) with ht
  have ht0 : 0 ≤ t := mul_nonneg hl0.le (k4 hωG hz).1
  have hlimQ : liminf (fun n => Q n ω) atTop =
      ENNReal.ofReal (Real.exp (l ^ 2 * D0 / 2) * (Real.cos t + Real.sin t) - 1) := by
    refine (tendsto_const_nhds.congr' ?_).liminf_eq
    filter_upwards [hDe, hSe] with n h1 h2
    simp only [hQ]
    rw [indicator_of_mem (show ω ∈ G ∩ S n from ⟨hωG, h2⟩), k2 hωG hz n h2, h1]
  have hz0 : Real.exp (l ^ 2 * D0 / 2) * (Real.cos t + Real.sin t) - 1 ≤ 0 :=
    ENNReal.ofReal_eq_zero.1 (hlimQ ▸ k1)
  have hD00 : 0 ≤ D0 := by
    obtain ⟨n, hn⟩ := hDe.exists
    rw [← hn]; exact hD0 n ω
  have he1 := Real.add_one_le_exp (l ^ 2 * D0 / 2)
  have hk3 := k3 hωG hz
  have hlD : 0 ≤ l ^ 2 * D0 := by positivity
  have h5 : l ^ 2 * D0 / 2 + t / 4 ≤ 0 := by nlinarith
  have ht1 : t = 0 := by linarith
  have hD1 : D0 = 0 := by
    have : l ^ 2 * D0 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  refine ⟨?_, hDe.mono fun n hn => hn.trans hD1⟩
  have h6 : σ * (vB ω z - vC ω z) = 0 := (mul_eq_zero.1 ht1).resolve_left hl0.ne'
  have h7 : vB ω z - vC ω z = 0 := (mul_eq_zero.1 h6).resolve_left (fun h => by simp [h] at hσ)
  linarith

end CriticalFK.P802
