import CriticalFK.P1326Conv

/-! P1326: the limit of the finite Gaussian identities, for tests of `U` (compare `P1208Limit`).
`D φ` is the zero boundary part of the field tested against `φ`, and `K φ - D φ` is recorded. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N37_4Fin (lapT lapT_apply)
open scoped Real ENNReal NNReal InnerProductSpace
namespace CriticalFK.P1326
open S10 P1180 P1208 P1308

/-! ### The finite exponent -/

variable {U : Window}

/-- The projection of a test of `U` on the energy space of `W`. -/
def rvU {W : Window} (hW : ZBAdmissible W) : Test U →ₗ[ℝ] HH where
  toFun φ := rv W (pl φ)
  map_add' φ ψ := by rw [pl_add, rv_add hW]
  map_smul' a φ := by rw [pl_smul, rv_smul hW]; rfl

variable {s : Finset (Test U)} (t : Test U → ℝ)

/-- A combination of tests, each reduced by the direction chosen for it. -/
def chi (c : ↥s → ℕ) : Test U := ∑ ψ : ↥s, t ψ.1 • (ψ.1 - lapT U (du U (c ψ)))

def tot (s : Finset (Test U)) (t : Test U → ℝ) : ℝ := ∑ ψ : ↥s, |t ψ.1|

theorem rv_du {W : Window} (hW : ZBAdmissible W) (hWU : W ≤ U) {k : ℕ}
    (hk : tsupport (dir k).1 ⊆ points W) : rv W (pl (lapT U (du U k))) = gd (dir k) := by
  rw [pl_lap, dr_du (hk.trans hWU)]
  exact rv_lap hW (⟨(dir k).1, (dir k).2.1, (dir k).2.2.1, hk⟩ : zsSub (W : Set ℂ))

theorem rv_chi {W : Window} (hW : ZBAdmissible W) (hWU : W ≤ U) (c : ↥s → ℕ)
    (hc : ∀ ψ : ↥s, tsupport (dir (c ψ)).1 ⊆ points W) :
    rv W (pl (chi t c)) = ∑ ψ : ↥s, t ψ.1 • (rv W (pl ψ.1) - gd (dir (c ψ))) := by
  show rvU hW (chi t c) = _
  unfold chi
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [map_smul, map_sub]
  have : rvU hW (lapT U (du U (c ψ))) = gd (dir (c ψ)) := rv_du hW hWU (hc ψ)
  rw [this]; rfl

theorem chi_small {W : Window} (hW : ZBAdmissible W) (hWU : W ≤ U) (n : ℕ) :
    ‖rv W (pl (chi t fun ψ : ↥s => sel (pl ψ.1) n W))‖ ≤ tot s t * (1 / 2 : ℝ) ^ n := by
  rw [rv_chi t hW hWU _ fun ψ => (sel_dist hW (pl ψ.1) n).1, tot, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sel_dist hW (pl ψ.1) n).2.le (abs_nonneg _)

/-- The factor of the `k`-th direction. -/
def fk (k : ℕ) (a : ℝ) (χ : Test U) : ℂ := factor (du U k) χ a

/-- The exponent at stage `n`. -/
theorem fk_eq {W : Window} (hW : ZBAdmissible W) (hWU : W ≤ U) {k : ℕ}
    (hk : tsupport (dir k).1 ⊆ points W) (a : ℝ) (χ : Test U) : fk k a χ =
      (Real.exp (-(a ^ 2 * ‖gd (dir k)‖ ^ 2 / 2) - a * ⟪rv W (pl χ), gd (dir k)⟫_ℝ) : ℝ) := by
  rw [fk, factor_eq, dr_du (hk.trans hWU), fac_eq hW hk]

theorem fk_bound {W : Window} (hW : ZBAdmissible W) (hWU : W ≤ U) (φ : Test U) (n : ℕ) (a : ℝ) :
    ‖fk (sel (pl φ) n W) a (chi t fun ψ : ↥s => sel (pl ψ.1) n W)‖ ≤
      Real.exp (tot s t ^ 2 / 2) := by
  rw [fk_eq hW hWU (sel_dist hW (pl φ) n).1, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  set v := gd (dir (sel (pl φ) n W))
  set u := rv W (pl (chi t fun ψ : ↥s => sel (pl ψ.1) n W))
  have h0 : 0 ≤ tot s t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ‖u‖ ≤ tot s t := (chi_small t hW hWU n).trans
    (mul_le_of_le_one_right h0 (pow_le_one₀ (by norm_num) (by norm_num)))
  have h2 : |a * ⟪u, v⟫_ℝ| ≤ tot s t * (|a| * ‖v‖) := by
    rw [abs_mul]
    calc |a| * |⟪u, v⟫_ℝ| ≤ |a| * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg a)
      _ ≤ |a| * (tot s t * ‖v‖) := by gcongr
      _ = _ := by ring
  have h3 : a ^ 2 * ‖v‖ ^ 2 = (|a| * ‖v‖) ^ 2 := by rw [mul_pow, sq_abs]
  rw [h3]
  nlinarith [neg_abs_le (a * ⟪u, v⟫_ℝ), sq_nonneg (tot s t - |a| * ‖v‖)]

theorem fk_tendsto {W : Window} (hW : ZBAdmissible W) (hWU : W ≤ U) (φ : Test U) (a : ℝ) :
    Tendsto (fun n => fk (sel (pl φ) n W) a (chi t fun ψ : ↥s => sel (pl ψ.1) n W)) atTop
      (𝓝 (Real.exp (-(a ^ 2 * greenCov (points W) φ φ / 2)) : ℝ)) := by
  have hz : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Tendsto (fun n => gd (dir (sel (pl φ) n W))) atTop (𝓝 (rv W (pl φ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
    rw [norm_sub_rev]; exact (sel_dist hW (pl φ) n).2.le
  have h2 : Tendsto (fun n => rv W (pl (chi t fun ψ : ↥s => sel (pl ψ.1) n W))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => chi_small t hW hWU n) ?_
    simpa using hz.const_mul (tot s t)
  have h3 : ‖rv W (pl φ)‖ ^ 2 = greenCov (points W) φ φ := by
    have h := norm_rv_sq hW (pl φ)
    rw [coe_pl] at h; exact h
  have h4 := ((((h1.norm.pow 2).const_mul (a ^ 2)).div_const 2).neg).sub
    ((h2.inner (𝕜 := ℝ) h1).const_mul a)
  rw [inner_zero_left, mul_zero, sub_zero, h3] at h4
  have h5 := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp h4)
  exact h5.congr fun n => (fk_eq hW hWU (sel_dist hW (pl φ) n).1 a _).symm

/-! ### Integrals over recorded events -/

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {K : Ω → Fld U} {W : Ω → Window}

/-- The choices made for all tests of a finite family. -/
def jx (s : Finset (Test U)) (W : Ω → Window) (n : ℕ) (ω : Ω) : ↥s → ℕ :=
  fun ψ => sel (pl ψ.1) n (W ω)

omit mΩ in
theorem measurable_ixs [mΩ : MeasurableSpace Ω] {W : Ω → Window} (hW : Measurable W) (φ : Test U)
    (n : ℕ) : Measurable fun ω => (sel (pl φ) n (W ω), jx s W n ω) :=
  ((measurable_sel (pl φ) n).comp hW).prodMk
    (measurable_pi_iff.2 fun ψ => (measurable_sel (pl ψ.1) n).comp hW)

theorem measurable_fks (a : ℝ) :
    Measurable fun c : ℕ × (↥s → ℕ) => fk c.1 a (chi t c.2) :=
  measurable_of_countable _

omit mΩ in
theorem K_chi (ω : Ω) (n : ℕ) : K ω (chi t (jx s W n ω)) =
    ∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - Dn K W n ψ.1 ω) := by
  unfold chi
  rw [map_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [map_smul, map_sub]; rfl

theorem FreshIn.meas_fk (F : FreshIn 𝒥 P U K W) (φ : Test U) (n : ℕ) (a : ℝ) :
    Measurable fun ω => fk (sel (pl φ) n (W ω)) a (chi t (jx s W n ω)) := by
  have h3 := (measurable_fks (s := s) t a).comp (measurable_ixs F.meas_W φ n)
  exact h3

theorem FreshIn.meas_Kc (F : FreshIn 𝒥 P U K W) (n : ℕ) :
    Measurable fun ω => K ω (chi t (jx s W n ω)) := by
  simp only [K_chi]
  exact Finset.measurable_sum _ fun ψ _ =>
    (((measurable_distOn_apply _).comp F.hK).sub (F.meas_Dn n ψ.1)).const_mul _

theorem FreshIn.int_fk [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) (φ : Test U) (n : ℕ) (a : ℝ) :
    Integrable (fun ω => fk (sel (pl φ) n (W ω)) a (chi t (jx s W n ω)) *
      cis (K ω (chi t (jx s W n ω)))) P := by
  refine Integrable.of_bound (C := Real.exp (tot s t ^ 2 / 2))
    ((F.meas_fk t φ n a).mul (P1155.cis_meas.comp (F.meas_Kc t n))).aestronglyMeasurable ?_
  filter_upwards [F.admW] with ω hω
  rw [norm_mul, P1155.cis_norm, mul_one]
  exact fk_bound t hω.2 hω.1 φ n a

/-- **The identity at stage `n`.** -/
theorem FreshIn.stage [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) {B : Set Ω}
    (hB : MeasurableSet[𝒥] B) (φ : Test U) (n : ℕ) (a : ℝ) :
    ∫ ω in B, cis (a * Dn K W n φ ω) * cis (K ω (chi t (jx s W n ω))) ∂P =
      ∫ ω in B, fk (sel (pl φ) n (W ω)) a (chi t (jx s W n ω)) *
        cis (K ω (chi t (jx s W n ω))) ∂P := by
  have hBm := F.le _ hB
  have i1 : Integrable (fun ω => cis (a * Dn K W n φ ω) * cis (K ω (chi t (jx s W n ω)))) P :=
    P1155.mul_cis_int (P1155.cis_int ((F.meas_Dn n φ).const_mul a)) (F.meas_Kc t n)
  have i2 := F.int_fk (s := s) t φ n a
  rw [← sub_eq_zero, ← integral_sub i1.integrableOn i2.integrableOn]
  let ρ : Ω → ℕ × (↥s → ℕ) := fun ω => (sel (pl φ) n (W ω), jx s W n ω)
  have hρ𝒥 : Measurable[𝒥] ρ := measurable_ixs (mΩ := 𝒥) F.hW φ n
  refine zero_pieces (hρ𝒥.mono F.le le_rfl) hBm (i1.integrableOn.sub i2.integrableOn) fun c => ?_
  let S : Set Ω := (B ∩ ρ ⁻¹' {c}) ∩
    W ⁻¹' {V | tsupport (dir c.1).1 ⊆ points V ∧ tsupport (dir c.1).1 ⊆ points U}
  have hS𝒥 : MeasurableSet[𝒥] S :=
    (hB.inter (hρ𝒥 (measurableSet_singleton c))).inter
      (F.hW ((meas_supp c.1).inter (MeasurableSet.const _)))
  have hS := F.le _ hS𝒥
  have hae : (B ∩ ρ ⁻¹' {c} : Set Ω) =ᵐ[P] S := by
    filter_upwards [F.admW] with ω hω
    refine propext ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
    have h1 : sel (pl φ) n (W ω) = c.1 := congrArg Prod.fst (show ρ ω = c from h.2)
    have h2 : tsupport (dir c.1).1 ⊆ points (W ω) := by
      rw [← h1]; exact (sel_dist hω.2 (pl φ) n).1
    exact ⟨h2, h2.trans hω.1⟩
  rw [setIntegral_congr_set hae]
  by_cases hne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  obtain ⟨ω₀, h0⟩ := hne
  have hf := F.fresh (du U c.1) S hS𝒥 (fun ω h => by rw [coe_du h0.2.2]; exact h.2.1)
    a (chi t c.2)
  have j1 : Integrable (fun ω => cis (K ω (chi t c.2 + a • lapT U (du U c.1)))) (P.restrict S) :=
    P1155.cis_int ((measurable_distOn_apply _).comp F.hK)
  have j2 : Integrable (fun ω => cis (K ω (chi t c.2))) (P.restrict S) :=
    P1155.cis_int ((measurable_distOn_apply _).comp F.hK)
  have hf' : ∫ ω in S, (cis (K ω (chi t c.2 + a • lapT U (du U c.1))) -
      factor (du U c.1) (chi t c.2) a * cis (K ω (chi t c.2))) ∂P = 0 := by
    rw [integral_sub j1 (j2.const_mul _), integral_const_mul, sub_eq_zero]
    exact hf
  rw [← hf']
  refine setIntegral_congr_fun hS fun ω hω => ?_
  have hc : ρ ω = c := hω.1.2
  have h1 : sel (pl φ) n (W ω) = c.1 := congrArg Prod.fst hc
  have h2 : jx s W n ω = c.2 := congrArg Prod.snd hc
  simp only [Dn, h1, h2, fk]
  rw [map_add, map_smul, smul_eq_mul, add_comm (K ω (chi t c.2)), P1155.cis_add]

/-- **The identity in the limit.** -/
theorem FreshIn.limit [IsFiniteMeasure P] (F : FreshIn 𝒥 P U K W) {D : Test U → Ω → ℝ}
    (hlim : ∀ φ, ∀ᵐ ω ∂P, Tendsto (fun n => Dn K W n φ ω) atTop (𝓝 (D φ ω)))
    {B : Set Ω} (hB : MeasurableSet[𝒥] B) (φ : Test U) (a : ℝ) :
    ∫ ω in B, cis (a * D φ ω) * cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P =
      ∫ ω in B, ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) *
        cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P := by
  have hall : ∀ᵐ ω ∂P, ∀ ψ : ↥s, Tendsto (fun n => Dn K W n ψ.1 ω) atTop (𝓝 (D ψ.1 ω)) :=
    ae_all_iff.2 fun ψ => hlim ψ.1
  have hc := N27_1Fin.cis_cont
  have hX : ∀ᵐ ω ∂P, Tendsto (fun n => cis (K ω (chi t (jx s W n ω)))) atTop
      (𝓝 (cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)))) := by
    filter_upwards [hall] with ω h
    simp only [K_chi]
    exact (hc.tendsto _).comp (tendsto_finsetSum _ fun ψ _ =>
      ((tendsto_const_nhds.sub (h ψ)).const_mul _))
  have l1 : Tendsto (fun n => ∫ ω in B, cis (a * Dn K W n φ ω) * cis (K ω (chi t (jx s W n ω))) ∂P)
      atTop (𝓝 (∫ ω in B, cis (a * D φ ω) * cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) (ae_restrict_of_ae ?_)
    · exact ((P1155.cis_meas.comp ((F.meas_Dn n φ).const_mul a)).mul
        (P1155.cis_meas.comp (F.meas_Kc t n))).aestronglyMeasurable
    · rw [norm_mul, P1155.cis_norm, P1155.cis_norm, mul_one]
    · filter_upwards [hX, hlim φ] with ω h1 h2
      exact ((hc.tendsto _).comp (h2.const_mul a)).mul h1
  have l2 : Tendsto (fun n => ∫ ω in B, fk (sel (pl φ) n (W ω)) a (chi t (jx s W n ω)) *
        cis (K ω (chi t (jx s W n ω))) ∂P) atTop
      (𝓝 (∫ ω in B, ((Real.exp (-(a ^ 2 * greenCov (points (W ω)) φ φ / 2)) : ℝ) : ℂ) *
        cis (∑ ψ : ↥s, t ψ.1 * (K ω ψ.1 - D ψ.1 ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (tot s t ^ 2 / 2))
      (fun n => (F.int_fk t φ n a).integrableOn.aestronglyMeasurable)
      (integrable_const _) (fun n => ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
    · filter_upwards [F.admW] with ω hω
      rw [norm_mul, P1155.cis_norm, mul_one]
      exact fk_bound t hω.2 hω.1 φ n a
    · filter_upwards [hX, F.admW] with ω h1 h2
      exact (fk_tendsto t h2.2 h2.1 φ a).mul h1
  exact tendsto_nhds_unique (l1.congr fun n => F.stage t hB φ n a) l2

end CriticalFK.P1326
