import CriticalFK.P25Mean
import CriticalFK.P25Key
import InteractingSLE.WangWu.GrowthVariance
import InteractingSLE.Spec.Sec7.Lemma78MeanReal

/-! P25: a local set with bounded mean, tested through the set, comes near a given point with
small probability (power of the distance). -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
open Disc
universe u

/-- Variance of one normalized bump in the complement. -/
def vn (δ : ℝ) (hδ : 0 < δ) (S : Set ℂ) (y : ℂ) : ℝ := covJ δ hδ S y y / (δ ^ 2 * bumpMass) ^ 2

theorem rd_eq (δ : ℝ) (hδ : 0 < δ) (S S' : Set ℂ) (y : ℂ) :
    rd δ hδ S S' y = vn δ hδ S y - vn δ hδ S' y := by rw [rd, sub_div]; rfl

theorem vn_nonneg {δ : ℝ} (hδ : 0 < δ) {S : Set ℂ} (hS : IsOpen (H \ S)) (y : ℂ) :
    0 ≤ vn δ hδ S y :=
  div_nonneg (zeroGFFTestCov_self_nonneg hS sdiff_subset _) (sq_nonneg _)

theorem vn_mono {δ : ℝ} (hδ : 0 < δ) {S S' : Set ℂ} (hS : IsOpen (H \ S)) (hS' : IsOpen (H \ S'))
    (h : S ⊆ S') (y : ℂ) : vn δ hδ S' y ≤ vn δ hδ S y :=
  div_le_div_of_nonneg_right (zeroGFFTestCov_mono hS' hS (sdiff_subset_sdiff_right h)
    sdiff_subset _) (sq_nonneg _)

/-- The constant of the bound of the variance. -/
def c1 : ℝ := (expNegInvGlue 1 * Real.pi / bumpMass) ^ 2 + 1
theorem c1_pos : 0 < c1 := by unfold c1; positivity

theorem vn_le {δ : ℝ} (hδ : 0 < δ) {S : Set ℂ} (hS : IsOpen (H \ S)) (y : ℂ) :
    vn δ hδ S y ≤ c1 * (Real.log ((‖y‖ + δ) / δ) + 8) := by
  have hH : IsOpen (H \ (∅ : Set ℂ)) := by rw [sdiff_empty]; exact QuantumZipper.isOpen_H
  refine (vn_mono hδ hH hS (empty_subset S) y).trans ?_
  have hm : 0 < δ ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  have h0 : 0 ≤ Real.log ((‖y‖ + δ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ]; linarith [norm_nonneg y])
  set ψ : TestOn upperHalfPlaneOpens := (δ ^ 2 * bumpMass)⁻¹ • bumpTestH δ hδ y with hψ
  have hψa : ∀ w, ψ w = (δ ^ 2 * bumpMass)⁻¹ * bumpTestH δ hδ y w := fun w => rfl
  have h1 := WangWu.zeroGFFTestCov_le_of_abs_le_normBump ψ (x := y) hδ (fun w => by
      rw [hψa, bumpTestH_apply]
      split_ifs with h
      · rw [WangWu.normBump, div_eq_inv_mul]
      · simp)
  have h2 : vn δ hδ ∅ y = zeroGFFTestCov H ψ ψ := by
    have e := zeroGFFTestCov_smul_self QuantumZipper.isOpen_H subset_rfl (δ ^ 2 * bumpMass)⁻¹
      (bumpTestH δ hδ y)
    rw [vn, covJ, sdiff_empty, div_eq_inv_mul, ← inv_pow]
    exact e.symm
  rw [h2]
  refine h1.trans ?_
  rw [c1]; nlinarith

theorem vn_H {S : Set ℂ} (hS : IsOpen (H \ S)) {z : ℂ} {φ f : ℂ → ℂ}
    (hV : Cell (connectedComponentIn (H \ S) z) z φ f) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      vn δ hδ ∅ z - vn δ hδ S z = Real.log (2 * z.im) - Real.log (cr φ z) := by
  have hz := connectedComponentIn_subset _ _ hV.mem
  filter_upwards [eventually_Fr hS hz] with δ hF hδ
  have hi : δ < z.im := by have := hF.1; linarith
  obtain ⟨o1, -, o3⟩ := cell_facts hS (z := z) rfl
  have b := o3 z hV.mem δ (hF.sub hδ)
  have e := rcov_cell sdiff_subset hV (connectedComponentIn_subset _ _) o1 hδ b b
  rw [greenDiff_diag ((connectedComponentIn_subset _ _).trans sdiff_subset) hV hV.mem] at e
  rw [← e, vn, vn, covJ_eq hδ _ hi hi, covJ_eq hδ _ hi hi, sdiff_empty, rcov, sub_div]

variable {Ω : Type u} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA : Ω → DistOn upperHalfPlaneOpens} {A : Ω → Set ℂ}
  {vA : Ω → ℂ → ℝ}

/-- The law of one bump without any record. -/
theorem condGauss_bot (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) {δ : ℝ} (hδ : 0 < δ) (y : ℂ) :
    CondGauss ⊥ P (fun ω => h ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass)) (fun _ => 0)
      (fun _ => vn δ hδ ∅ y) := by
  have h0 : Measurable[⊥, hittingSigma] fun _ : Ω => (∅ : Set ℂ) :=
    @measurable_const _ _ hittingSigma ⊥ _
  have hc : IsCondZeroBoundaryGFF P ⊥ (fun _ => H \ (∅ : Set ℂ))
      fun ω => h ω - (0 : DistOn upperHalfPlaneOpens) := by
    simp only [sdiff_empty]; exact Sec7.isCondZeroBoundaryGFF_bot hh
  have := condGauss_bump (𝒢 := ⊥) (P := P) (h := h) (g := fun _ => 0) (A := fun _ => ∅) bot_le h0
    (fun _ => ⟨empty_subset _, by rw [sdiff_empty]; exact QuantumZipper.isOpen_H⟩) measurable_const hc hδ y
  have e : (fun _ : Ω => (0 : DistOn upperHalfPlaneOpens) (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass)) =
      fun _ => 0 := by funext ω; simp
  rw [e] at this
  exact this

/-- Exponential moment of the loss of variance. -/
theorem exp_moment (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hA : LSet 𝒢 P h A gA vA)
    {δ : ℝ} (hδ : 0 < δ) (z : ℂ) {l : ℝ} (hK : ∀ᵐ ω ∂P, |l * pt δ hδ (gA ω) z| ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l ^ 2 * (vn δ hδ ∅ z - vn δ hδ (A ω) z) / 2)) ∂P ≤ 2 := by
  have hX : Measurable fun ω => h ω (bumpTestH δ hδ z) / (δ ^ 2 * bumpMass) :=
    ((measurable_distOn_apply _).comp hh.measurable).div_const _
  obtain ⟨hi, h1, -⟩ := key_cos hX (condGauss_bot hh hδ z)
    (condGauss_bump hA.le hA.meas hA.rel hA.gm hA.cond hδ z) bot_le (M := vn δ hδ ∅ z)
    (fun _ => le_rfl) (G := univ) MeasurableSet.univ l
  rw [setIntegral_univ, probReal_univ] at h1
  have hi' : Integrable (fun ω => Real.exp (l ^ 2 * (vn δ hδ ∅ z - vn δ hδ (A ω) z) / 2)) P := hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun ω => (Real.exp_pos _).le),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hic : Integrable (fun ω => Real.exp (l ^ 2 * (vn δ hδ ∅ z - vn δ hδ (A ω) z) / 2) *
      Real.cos (l * (gA ω (bumpTestH δ hδ z) / (δ ^ 2 * bumpMass) - 0))) P := by
    have hp : Measurable fun ω => gA ω (bumpTestH δ hδ z) / (δ ^ 2 * bumpMass) :=
      ((measurable_distOn_apply _).comp (hA.gm.mono hA.le le_rfl)).div_const _
    refine hi'.mul_bdd (c := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (Real.measurable_cos.comp ((hp.sub measurable_const).const_mul l)).aestronglyMeasurable
    · exact Real.abs_cos_le_one _
  have : ∫ ω, Real.exp (l ^ 2 * (vn δ hδ ∅ z - vn δ hδ (A ω) z) / 2) / 2 ∂P ≤ 1 := by
    refine le_trans ?_ h1.le
    refine integral_mono_ae (hi'.div_const 2) hic ?_
    filter_upwards [hK] with ω hω
    have hc := Real.one_sub_sq_div_two_le_cos (x := l * pt δ hδ (gA ω) z)
    have h2 : (l * pt δ hδ (gA ω) z) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (l * pt δ hδ (gA ω) z)]
    have h3 : (1 : ℝ) / 2 ≤ Real.cos (l * pt δ hδ (gA ω) z) := by linarith
    simp only [sub_zero]
    have := mul_le_mul_of_nonneg_left h3
      (Real.exp_pos (l ^ 2 * (vn δ hδ ∅ z - vn δ hδ (A ω) z) / 2)).le
    refine le_trans (le_of_eq (by ring)) this
  rw [integral_div] at this
  linarith

theorem small_prob (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hA : LSet 𝒢 P h A gA vA)
    {z : ℂ} (hz : 0 < z.im) (hzA : ∀ᵐ ω ∂P, z ∉ A ω) {l : ℝ}
    (hK : ∀ n, ∀ᵐ ω ∂P, |l * pt (dn n) (dn_pos n) (gA ω) z| ≤ 1) {r : ℝ} (hr : 0 < r) :
    P {ω | ¬ Fr r (A ω) z} ≤ ENNReal.ofReal (2 * (24 * r / z.im) ^ (l ^ 2 / 2)) := by
  set s := l ^ 2 / 2 with hs
  have hs0 : 0 ≤ s := by positivity
  by_cases hry : z.im ≤ r
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 : ℝ) ≤ (24 * r / z.im) ^ s :=
      Real.one_le_rpow (by rw [one_le_div hz]; linarith) hs0
    linarith
  push Not at hry
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Real.exp (l ^ 2 *
    (vn (dn n) (dn_pos n) ∅ z - vn (dn n) (dn_pos n) (A ω) z) / 2)) with hF
  have mA : Measurable[mΩ, hittingSigma] A := hA.meas.mono hA.le le_rfl
  have mF : ∀ n, Measurable (F n) := fun n => by
    have h1 : Measurable fun ω => vn (dn n) (dn_pos n) (A ω) z :=
      ((condGauss_bump hA.le hA.meas hA.rel hA.gm hA.cond (dn_pos n) z).varM).mono hA.le le_rfl
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_const.sub h1).const_mul _).div_const _))
  have hI : ∫⁻ ω, liminf (fun n => F n ω) atTop ∂P ≤ 2 :=
    (lintegral_liminf_le mF).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (exp_moment hh hA (dn_pos n) z (hK n)))
  set e : ℝ := (z.im / (24 * r)) ^ s with he
  have he0 : 0 < e := by positivity
  have hsub : P {ω | ¬ Fr r (A ω) z} ≤ P {ω | ENNReal.ofReal e ≤ liminf (fun n => F n ω) atTop} := by
    refine measure_mono_ae ?_
    filter_upwards [hzA, hA.cells] with ω h1 h2 h3
    have hzS : z ∈ H \ A ω := ⟨hz, h1⟩
    obtain ⟨φ, f, hV⟩ := cell_of (hA.rel ω).2 hzS (h2 z hzS)
    have hlim : liminf (fun n => F n ω) atTop =
        ENNReal.ofReal (Real.exp (l ^ 2 * (Real.log (2 * z.im) - Real.log (cr φ z)) / 2)) := by
      refine (tendsto_const_nhds.congr' ?_).liminf_eq
      filter_upwards [dn_lim.eventually (vn_H (hA.rel ω).2 hV)] with n hn
      simp only [hF]; rw [hn (dn_pos n)]
    show ENNReal.ofReal e ≤ _
    rw [hlim]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcp := hV.cr_pos hV.mem
    have hc : cr φ z ≤ 48 * r := by
      refine (hV.cr_koebe hV.mem).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have h3' : ¬ (r < z.im ∧ Disjoint (A ω) (ball z r)) := h3
      have : ¬ Disjoint (A ω) (ball z r) := fun k => h3' ⟨hry, k⟩
      obtain ⟨w, hwA, hw⟩ := not_disjoint_iff.1 this
      refine (infDist_le_dist_of_mem (y := w) fun k =>
        (connectedComponentIn_subset _ _ k).2 hwA).trans ?_
      rw [dist_comm]; exact (mem_ball.1 hw).le
    rw [he, Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [← Real.log_div (by positivity) hcp.ne', show l ^ 2 * Real.log (2 * z.im / cr φ z) / 2 =
      Real.log (2 * z.im / cr φ z) * s by rw [hs]; ring]
    refine mul_le_mul_of_nonneg_right (Real.log_le_log (by positivity) ?_) hs0
    rw [div_le_div_iff₀ (by positivity) hcp]
    nlinarith
  have hmk := (mul_meas_ge_le_lintegral (μ := P) (Measurable.liminf mF) (ENNReal.ofReal e)).trans hI
  have he' : (24 * r / z.im) ^ s = e⁻¹ := by
    rw [he, ← Real.inv_rpow (by positivity), inv_div]
  rw [he', ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos he0, ← div_eq_mul_inv]
  refine hsub.trans ((ENNReal.le_div_iff_mul_le (Or.inl (by simpa using he0))
    (Or.inl ENNReal.ofReal_ne_top)).2 ?_)
  rw [mul_comm]; simpa using hmk

end CriticalFK.P25
