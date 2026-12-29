import CriticalFK.P1208Conv

/-! P1208: the limit of the finite Gaussian identities. `D φ` is the zero boundary part of the
field tested against `φ`, and `K φ - D φ` is recorded. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180

/-! ### The finite exponent -/

def rvL {W : Window} (hW : ZBAdmissible W) : PlaneTest →ₗ[ℝ] HH where
  toFun := rv W
  map_add' := rv_add hW
  map_smul' := rv_smul hW

variable {s : Finset PlaneTest} (t : PlaneTest → ℝ)

/-- A combination of tests, each reduced by the direction chosen for it. -/
def cchi (c : ↥s → ℕ) : PlaneTest := ∑ ψ : ↥s, t ψ.1 • (ψ.1 - lap (dir (c ψ)))

def ctot (s : Finset PlaneTest) (t : PlaneTest → ℝ) : ℝ := ∑ ψ : ↥s, |t ψ.1|

theorem rv_cchi {W : Window} (hW : ZBAdmissible W) (c : ↥s → ℕ)
    (hc : ∀ ψ : ↥s, tsupport (dir (c ψ)).1 ⊆ points W) :
    rv W (cchi t c) = ∑ ψ : ↥s, t ψ.1 • (rv W ψ.1 - gd (dir (c ψ))) := by
  show rvL hW (cchi t c) = _
  unfold cchi
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [map_smul, map_sub]
  have : rvL hW (lap (dir (c ψ))) = gd (dir (c ψ)) :=
    rv_lap hW (⟨(dir (c ψ)).1, (dir (c ψ)).2.1, (dir (c ψ)).2.2.1, hc ψ⟩ : zsSub (W : Set ℂ))
  rw [this]; rfl

theorem cchi_small {W : Window} (hW : ZBAdmissible W) (n : ℕ) :
    ‖rv W (cchi t fun ψ : ↥s => sel ψ.1 n W)‖ ≤ ctot s t * (1 / 2 : ℝ) ^ n := by
  rw [rv_cchi t hW _ fun ψ => (sel_dist hW ψ.1 n).1, ctot, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sel_dist hW ψ.1 n).2.le (abs_nonneg _)

/-- The exponent at stage `n`. -/
theorem fac_eq {W : Window} (hW : ZBAdmissible W) {θ : Dir} (hθ : tsupport θ.1 ⊆ points W) (a : ℝ)
    (χ : PlaneTest) : fac θ a χ =
      (Real.exp (-(a ^ 2 * ‖gd θ‖ ^ 2 / 2) - a * ⟪rv W χ, gd θ⟫_ℝ) : ℝ) := by
  rw [fac, inner_rv_dir hW χ hθ, norm_gd_sq]

theorem fac_bound {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) (n : ℕ) (a : ℝ) :
    ‖fac (dir (sel φ n W)) a (cchi t fun ψ : ↥s => sel ψ.1 n W)‖ ≤
      Real.exp (ctot s t ^ 2 / 2) := by
  rw [fac_eq hW (sel_dist hW φ n).1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Real.exp_le_exp]
  set v := gd (dir (sel φ n W))
  set u := rv W (cchi t fun ψ : ↥s => sel ψ.1 n W)
  have h0 : 0 ≤ ctot s t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖u‖ ≤ ctot s t := (cchi_small t hW n).trans
    (mul_le_of_le_one_right h0 (pow_le_one₀ (by norm_num) (by norm_num)))
  have h2 : |a * ⟪u, v⟫_ℝ| ≤ ctot s t * (|a| * ‖v‖) := by
    rw [abs_mul]
    calc |a| * |⟪u, v⟫_ℝ| ≤ |a| * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg a)
      _ ≤ |a| * (ctot s t * ‖v‖) := by gcongr
      _ = _ := by ring
  have h3 : a ^ 2 * ‖v‖ ^ 2 = (|a| * ‖v‖) ^ 2 := by rw [mul_pow, sq_abs]
  rw [h3]
  nlinarith [neg_abs_le (a * ⟪u, v⟫_ℝ), sq_nonneg (ctot s t - |a| * ‖v‖)]

theorem fac_tendsto {W : Window} (hW : ZBAdmissible W) (φ : PlaneTest) (a : ℝ) :
    Tendsto (fun n => fac (dir (sel φ n W)) a (cchi t fun ψ : ↥s => sel ψ.1 n W)) atTop
      (𝓝 (Real.exp (-(a ^ 2 * greenCov (points W) φ φ / 2)) : ℝ)) := by
  have hz : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun n => gd (dir (sel φ n W))) atTop (𝓝 (rv W φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
    rw [norm_sub_rev]; exact (sel_dist hW φ n).2.le
  have h2 : Tendsto (fun n => rv W (cchi t fun ψ : ↥s => sel ψ.1 n W)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => cchi_small t hW n) ?_
    simpa using hz.const_mul (ctot s t)
  have h3 : ‖rv W φ‖ ^ 2 = greenCov (points W) φ φ := norm_rv_sq hW φ
  have h4 := ((((h1.norm.pow 2).const_mul (a ^ 2)).div_const 2).neg).sub
    ((h2.inner (𝕜 := ℝ) h1).const_mul a)
  rw [inner_zero_left, mul_zero, sub_zero, h3] at h4
  have h5 := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp h4)
  exact h5.congr fun n => (fac_eq hW (sel_dist hW φ n).1 a _).symm

/-! ### Integrals over recorded events -/

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {K : Ω → PlaneField} {G : Set Ω} {W : Ω → Window}

theorem zero_pieces {C : Type} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {ρ : Ω → C} (hρ : Measurable ρ) {B : Set Ω} (hB : MeasurableSet B) {Z : Ω → ℂ}
    (hZ : IntegrableOn Z B P) (h : ∀ c, ∫ ω in B ∩ ρ ⁻¹' {c}, Z ω ∂P = 0) :
    ∫ ω in B, Z ω ∂P = 0 := by
  have e : B = ⋃ c, B ∩ ρ ⁻¹' {c} := by ext ω; simp
  have hs := hasSum_integral_iUnion (μ := P) (f := Z)
    (fun c => hB.inter (hρ (measurableSet_singleton c)))
    (fun c d hcd => disjoint_left.2 fun ω h1 h2 => hcd (h1.2.symm.trans h2.2)) (e ▸ hZ)
  rw [← e] at hs
  simp only [h] at hs
  exact hs.unique hasSum_zero

/-- The choices made for all tests of a finite family. -/
def jx (s : Finset PlaneTest) (W : Ω → Window) (n : ℕ) (ω : Ω) : ↥s → ℕ := fun ψ => sel ψ.1 n (W ω)

omit mΩ in
theorem measurable_ixs [mΩ : MeasurableSpace Ω] {W : Ω → Window} (hW : Measurable W) (φ : PlaneTest)
    (n : ℕ) : Measurable fun ω => (sel φ n (W ω), jx s W n ω) :=
  ((measurable_sel φ n).comp hW).prodMk
    (measurable_pi_iff.2 fun ψ => (measurable_sel ψ.1 n).comp hW)

theorem FreshOn.meas_jx (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) (n : ℕ) :
    Measurable[𝒥] fun ω => (sel φ n (W ω), jx s W n ω) := measurable_ixs (mΩ := 𝒥) F.hW φ n

theorem measurable_facs (a : ℝ) :
    Measurable fun c : ℕ × (↥s → ℕ) => fac (dir c.1) a (cchi t c.2) :=
  measurable_of_countable _

omit mΩ in
theorem K_cchi (ω : Ω) (n : ℕ) : K ω (cchi t (jx s W n ω)) =
    ∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - Dn K W n ψ.1 ω) := by
  unfold cchi
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [map_smul, map_sub]; rfl

theorem FreshOn.meas_fac (F : FreshOn 𝒥 P K G W) (φ : PlaneTest) (n : ℕ) (a : ℝ) :
    Measurable fun ω => fac (dir (sel φ n (W ω))) a (cchi t (jx s W n ω)) := by
  have h2 : Measurable fun ω => (sel φ n (W ω), jx s W n ω) :=
    measurable_ixs (F.hW.mono F.le le_rfl) φ n
  have h3 := (measurable_facs (s := s) t a).comp h2
  exact h3

theorem FreshOn.meas_Kc (F : FreshOn 𝒥 P K G W) (n : ℕ) :
    Measurable fun ω => K ω (cchi t (jx s W n ω)) := by
  simp only [K_cchi]
  exact Finset.measurable_sum _ fun ψ _ =>
    (((measurable_distOn_apply _).comp F.hK).sub (F.meas_Dn n ψ.1)).const_mul _

theorem FreshOn.int_fac [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) {B : Set Ω}
    (hB : MeasurableSet B) (hBG : B ⊆ G) (φ : PlaneTest) (n : ℕ) (a : ℝ) :
    IntegrableOn (fun ω => fac (dir (sel φ n (W ω))) a (cchi t (jx s W n ω)) *
      cis (K ω (cchi t (jx s W n ω)))) B P := by
  refine Integrable.of_bound (C := Real.exp (ctot s t ^ 2 / 2))
    ((F.meas_fac t φ n a).mul (P1155.cis_meas.comp (F.meas_Kc t n))).aestronglyMeasurable ?_
  refine (ae_restrict_iff' hB).2 ?_
  filter_upwards [F.adm] with ω hω hB'
  rw [norm_mul, P1155.cis_norm, mul_one]
  exact fac_bound t (hω (hBG hB')) φ n a

/-- **The identity at stage `n`.** -/
theorem FreshOn.stage [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) {B : Set Ω}
    (hB : MeasurableSet[𝒥] B) (hBG : B ⊆ G) (φ : PlaneTest) (n : ℕ) (a : ℝ) :
    ∫ ω in B, cis (a * Dn K W n φ ω) * cis (K ω (cchi t (jx s W n ω))) ∂P =
      ∫ ω in B, fac (dir (sel φ n (W ω))) a (cchi t (jx s W n ω)) *
        cis (K ω (cchi t (jx s W n ω))) ∂P := by
  have hBm := F.le _ hB
  have i1 : Integrable (fun ω => cis (a * Dn K W n φ ω) * cis (K ω (cchi t (jx s W n ω)))) P :=
    P1155.mul_cis_int (P1155.cis_int ((F.meas_Dn n φ).const_mul a)) (F.meas_Kc t n)
  have i2 := F.int_fac (s := s) t hBm hBG φ n a
  rw [← sub_eq_zero, ← integral_sub i1.integrableOn i2]
  let ρ : Ω → ℕ × (↥s → ℕ) := fun ω => (sel φ n (W ω), jx s W n ω)
  have hρ𝒥 : Measurable[𝒥] ρ := F.meas_jx (s := s) φ n
  refine zero_pieces (hρ𝒥.mono F.le le_rfl) hBm (i1.integrableOn.sub i2) fun c => ?_
  let S : Set Ω := (B ∩ ρ ⁻¹' {c}) ∩ W ⁻¹' {V | tsupport (dir c.1).1 ⊆ points V}
  have hS𝒥 : MeasurableSet[𝒥] S :=
    (hB.inter (hρ𝒥 (measurableSet_singleton c))).inter (F.hW (meas_supp c.1))
  have hS := F.le _ hS𝒥
  have hae : (B ∩ ρ ⁻¹' {c} : Set Ω) =ᵐ[P] S := by
    filter_upwards [F.adm] with ω hω
    refine propext ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    have h1 : sel φ n (W ω) = c.1 := congrArg Prod.fst (show ρ ω = c from h.2)
    show tsupport (dir c.1).1 ⊆ points (W ω)
    rw [← h1]; exact (sel_dist (hω (hBG h.1)) φ n).1
  rw [setIntegral_congr_set hae]
  have hf := (fresh_iff F.hK ((integrable_const (1 : ℂ)).indicator hS) (dir c.1)).1
    (F.fresh (dir c.1) S hS𝒥 (fun ω h => hBG h.1.1) fun ω h => h.2) a (cchi t c.2)
  rw [← hf, ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ S
  · have hc : ρ ω = c := hω.1.2
    have h1 : sel φ n (W ω) = c.1 := congrArg Prod.fst hc
    have h2 : jx s W n ω = c.2 := congrArg Prod.snd hc
    simp only [indicator_of_mem hω, one_mul, defect, Dn, h1, h2]
    rw [map_add, map_smul, smul_eq_mul, add_comm, P1155.cis_add]
  · simp [indicator_of_notMem hω]

/-- **The identity in the limit.** -/
theorem FreshOn.limit [IsFiniteMeasure P] (F : FreshOn 𝒥 P K G W) {D : PlaneTest → Ω → ℝ}
    (hlim : ∀ φ, ∀ᵐ ω ∂P, ω ∈ G → Tendsto (fun n => Dn K W n φ ω) atTop (𝓝 (D φ ω)))
    {B : Set Ω} (hB : MeasurableSet[𝒥] B) (hBG : B ⊆ G) (φ : PlaneTest) (a : ℝ) :
    ∫ ω in B, cis (a * D φ ω) * cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P =
      ∫ ω in B, ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) *
        cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P := by
  have hBm := F.le _ hB
  have hall : ∀ᵐ ω ∂P, ∀ ψ : ↥s, ω ∈ G → Tendsto (fun n => Dn K W n ψ.1 ω) atTop (𝓝 (D ψ.1 ω)) :=
    ae_all_iff.2 fun ψ => hlim ψ.1
  have hc := N27_1Fin.cis_cont
  have hX : ∀ᵐ ω ∂P, ω ∈ G → Tendsto (fun n => cis (K ω (cchi t (jx s W n ω)))) atTop
      (𝓝 (cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)))) := by
    filter_upwards [hall] with ω h hG
    simp only [K_cchi]
    exact (hc.tendsto _).comp (tendsto_finsetSum _ fun ψ _ =>
      ((tendsto_const_nhds.sub (h ψ hG)).const_mul _))
  have l1 : Tendsto (fun n => ∫ ω in B, cis (a * Dn K W n φ ω) * cis (K ω (cchi t (jx s W n ω))) ∂P)
      atTop (𝓝 (∫ ω in B, cis (a * D φ ω) * cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ((ae_restrict_iff' hBm).2 ?_)
    · exact ((P1155.cis_meas.comp ((F.meas_Dn n φ).const_mul a)).mul
        (P1155.cis_meas.comp (F.meas_Kc t n))).aestronglyMeasurable
    · rw [norm_mul, P1155.cis_norm, P1155.cis_norm, mul_one]
    · filter_upwards [hX, hlim φ] with ω h1 h2 hω
      exact ((hc.tendsto _).comp ((h2 (hBG hω)).const_mul a)).mul (h1 (hBG hω))
  have l2 : Tendsto (fun n => ∫ ω in B, fac (dir (sel φ n (W ω))) a (cchi t (jx s W n ω)) *
        cis (K ω (cchi t (jx s W n ω))) ∂P) atTop
      (𝓝 (∫ ω in B, ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) *
        cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (ctot s t ^ 2 / 2))
      (fun n => (F.int_fac t hBm hBG φ n a).aestronglyMeasurable)
      (integrable_const _) (fun n => (ae_restrict_iff' hBm).2 ?_) ((ae_restrict_iff' hBm).2 ?_)
    · filter_upwards [F.adm] with ω hω hB'
      rw [norm_mul, P1155.cis_norm, mul_one]
      exact fac_bound t (hω (hBG hB')) φ n a
    · filter_upwards [hX, F.adm] with ω h1 h2 hω
      exact (fac_tendsto t (h2 (hBG hω)) φ a).mul (h1 (hBG hω))
  exact tendsto_nhds_unique (l1.congr fun n => F.stage t hB hBG φ n a) l2

end CriticalFK.P1208
