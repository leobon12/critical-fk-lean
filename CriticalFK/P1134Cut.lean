import CriticalFK.P201Limit
import CriticalFK.P201Window
import IGBlueprint.Lib.N25_1FinIso

/-! P1134: a countable family of cutoffs subordinate to the basis of balls, the
finite products of it which exhaust a random open set, and the second moment of
a variable whose characters are those of a centred Gaussian mixture. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1134
open P201 (bl Cut exists_cut mulT)

def cutF (n : ℕ) : ℕ → ℂ → ℝ := (exists_cut (bl n)).choose
theorem cutF_spec (n : ℕ) : Cut (bl n) (cutF n) := (exists_cut (bl n)).choose_spec

/-- The ball of an index, and its bump. -/
def win (p : ℕ) : Window := bl p.unpair.1
def bmp (p : ℕ) : ℂ → ℝ := cutF p.unpair.1 p.unpair.2

theorem bmp_smooth (p : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bmp p) := (cutF_spec _).smooth _
theorem bmp_supp (p : ℕ) : tsupport (bmp p) ⊆ points (win p) := (cutF_spec _).supp _
theorem bmp_nn (p : ℕ) (z : ℂ) : 0 ≤ bmp p z := (cutF_spec _).nonneg _ z
theorem bmp_le (p : ℕ) (z : ℂ) : bmp p z ≤ 1 := (cutF_spec _).le_one _ z

theorem exists_bmp {V : Set ℂ} (hV : IsOpen V) {z : ℂ} (hz : z ∈ V) :
    ∃ p, points (win p) ⊆ V ∧ bmp p z = 1 := by
  obtain ⟨n, h1, h2⟩ := P201.exists_bl hV hz
  obtain ⟨j, hj⟩ := ((cutF_spec n).event z h1).exists
  refine ⟨Nat.pair n j, ?_, ?_⟩
  · unfold win; rw [Nat.unpair_pair]; exact h2
  · unfold bmp; rw [Nat.unpair_pair]; exact hj

/-- The union cutoff of finitely many bumps. -/
def chi (s : Finset ℕ) (z : ℂ) : ℝ := 1 - ∏ p ∈ s, (1 - bmp p z)

theorem chi_smooth (s : Finset ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chi s) :=
  contDiff_const.sub (contDiff_prod fun p _ => contDiff_const.sub (bmp_smooth p))

theorem prod_mem (s : Finset ℕ) (z : ℂ) :
    0 ≤ ∏ p ∈ s, (1 - bmp p z) ∧ ∏ p ∈ s, (1 - bmp p z) ≤ 1 :=
  ⟨Finset.prod_nonneg fun p _ => sub_nonneg.2 (bmp_le p z),
    Finset.prod_le_one₀ (fun p _ => sub_nonneg.2 (bmp_le p z)) fun p _ => by
      linarith [bmp_nn p z]⟩

theorem chi_nn (s : Finset ℕ) (z : ℂ) : 0 ≤ chi s z := by
  unfold chi; linarith [(prod_mem s z).2]
theorem chi_le (s : Finset ℕ) (z : ℂ) : chi s z ≤ 1 := by
  unfold chi; linarith [(prod_mem s z).1]

theorem chi_one {s : Finset ℕ} {p : ℕ} (hp : p ∈ s) {z : ℂ} (h : bmp p z = 1) : chi s z = 1 := by
  unfold chi
  rw [Finset.prod_eq_zero hp (by rw [h, sub_self]), sub_zero]

theorem chi_supp (s : Finset ℕ) : tsupport (chi s) ⊆ ⋃ p ∈ s, points (win p) := by
  have hc : IsClosed (⋃ p ∈ s, tsupport (bmp p)) :=
    isClosed_biUnion_finset fun p _ => isClosed_tsupport _
  refine (closure_minimal (fun z hz => ?_) hc).trans
    (iUnion₂_mono fun p _ => bmp_supp p)
  by_contra hn
  refine hz ?_
  have h1 : ∀ p ∈ s, bmp p z = 0 := fun p hp => image_eq_zero_of_notMem_tsupport fun h =>
    hn (mem_iUnion₂.2 ⟨p, hp, h⟩)
  unfold chi
  rw [Finset.prod_eq_one fun p hp => by rw [h1 p hp, sub_zero], sub_self]

/-- The first `N` indices with a given property. -/
def sel (N : ℕ) (Q : ℕ → Prop) : Finset ℕ := (Finset.range N).filter Q

theorem sel_measurable {X : Type} [MeasurableSpace X] (N : ℕ) {Q : X → ℕ → Prop}
    (hQ : ∀ p, MeasurableSet {x | Q x p}) : Measurable fun x => sel N (Q x) := by
  apply measurable_to_countable'
  intro s
  have he : (fun x => sel N (Q x)) ⁻¹' {s} = ⋂ p : ℕ, {x | (p < N ∧ Q x p) ↔ p ∈ s} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, sel, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_range, mem_iInter, mem_ofPred_eq]
  rw [he]
  refine MeasurableSet.iInter fun p => ?_
  have h1 : MeasurableSet {x | p < N ∧ Q x p} := (MeasurableSet.const _).inter (hQ p)
  by_cases hs : p ∈ s
  · simpa only [hs, iff_true] using h1
  · simpa only [hs, iff_false, Set.compl_ofPred] using h1.compl

theorem chi_event {Q : ℕ → Prop} {p : ℕ} (hp : Q p) {z : ℂ} (h : bmp p z = 1) :
    ∀ᶠ N in atTop, chi (sel N Q) z = 1 := by
  filter_upwards [eventually_gt_atTop p] with N hN
  exact chi_one (Finset.mem_filter.2 ⟨Finset.mem_range.2 hN, hp⟩) h

/-- A countable measurable index may be inserted into a family of measurable functions. -/
theorem comp_idx {X ι E : Type} [MeasurableSpace X] [MeasurableSpace E] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {f : ι → X → E} (hf : ∀ i, Measurable (f i)) {κ : X → ι}
    (hκ : Measurable κ) : Measurable fun x => f (κ x) x := by
  have h1 : Measurable fun q : X × ι => f q.2 q.1 := measurable_from_prod_countable_left hf
  exact h1.comp (measurable_id.prodMk hκ)

/-! ### Second moments from characters -/

theorem cos_limit (x : ℝ) : Tendsto (fun n : ℕ =>
    2 * (1 - Real.cos (((n : ℝ) + 1)⁻¹ * x)) * ((n : ℝ) + 1) ^ 2) atTop (𝓝 (x ^ 2)) := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * x / 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (x / 2)
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    rw [one_div]; ring
  have h1 : Tendsto (fun n : ℕ => (x * Real.sinc (((n : ℝ) + 1)⁻¹ * x / 2)) ^ 2) atTop
      (𝓝 (x ^ 2)) := by
    have := ((Real.continuous_sinc.tendsto 0).comp h0).const_mul x
    rw [Real.sinc_zero, mul_one] at this
    exact this.pow 2
  refine h1.congr fun n => ?_
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : 1 - Real.cos (((n : ℝ) + 1)⁻¹ * x) = 2 * Real.sin (((n : ℝ) + 1)⁻¹ * x / 2) ^ 2 := by
    have h := Real.cos_sq (((n : ℝ) + 1)⁻¹ * x / 2)
    rw [show 2 * (((n : ℝ) + 1)⁻¹ * x / 2) = ((n : ℝ) + 1)⁻¹ * x by ring] at h
    have h' := Real.sin_sq_add_cos_sq (((n : ℝ) + 1)⁻¹ * x / 2)
    linarith
  rw [h2]
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero (by positivity)]
    field_simp

/-- **The second moment of a mixture of centred Gaussian variables.** -/
theorem second_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z V : Ω → ℝ} (hZ : Measurable Z) (hV : Integrable V P) (hV0 : ∀ ω, 0 ≤ V ω)
    (hc : ∀ t : ℝ, ∫ ω, cis (t * Z ω) ∂P = ∫ ω, ((Real.exp (-(t ^ 2 * V ω) / 2) : ℝ) : ℂ) ∂P) :
    MemLp Z 2 P ∧ ∫ ω, Z ω ^ 2 ∂P ≤ ∫ ω, V ω ∂P := by
  let F : ℕ → Ω → ℝ := fun n ω => 2 * (1 - Real.cos (((n : ℝ) + 1)⁻¹ * Z ω)) * ((n : ℝ) + 1) ^ 2
  have hF0 : ∀ n ω, 0 ≤ F n ω := fun n ω => by
    have := Real.cos_le_one (((n : ℝ) + 1)⁻¹ * Z ω)
    have h1 : 0 ≤ 1 - Real.cos (((n : ℝ) + 1)⁻¹ * Z ω) := by linarith
    positivity
  have hFm : ∀ n, Measurable (F n) := fun n => by
    have := Real.measurable_cos.comp (hZ.const_mul ((n : ℝ) + 1)⁻¹)
    exact ((measurable_const.sub this).const_mul 2).mul_const _
  have hcos : ∀ t : ℝ, Integrable (fun ω => Real.cos (t * Z ω)) P := fun t =>
    Integrable.of_bound (Real.measurable_cos.comp (hZ.const_mul t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω => Real.abs_cos_le_one _)
  have hexp : ∀ t : ℝ, Integrable (fun ω => Real.exp (-(t ^ 2 * V ω) / 2)) P := fun t =>
    Integrable.of_bound ((show Continuous fun x : ℝ => Real.exp (-(t ^ 2 * x) / 2) by
      fun_prop).comp_aestronglyMeasurable hV.1) 1 (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have := mul_nonneg (sq_nonneg t) (hV0 ω)
        linarith)
  have hre : ∀ t : ℝ, ∫ ω, Real.cos (t * Z ω) ∂P = ∫ ω, Real.exp (-(t ^ 2 * V ω) / 2) ∂P := fun t => by
    have h1 := congrArg Complex.re (hc t)
    have hi : Integrable (fun ω => cis (t * Z ω)) P :=
      Integrable.of_bound (Lib.N25_1Fin.measurable_cis.comp (hZ.const_mul t)).aestronglyMeasurable 1
        (ae_of_all _ fun ω => (Lib.N25_1Fin.norm_cis _).le)
    rw [integral_complex_ofReal, Complex.ofReal_re] at h1
    rw [← h1]
    have h2 := integral_re (𝕜 := ℂ) hi
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h2
    show Real.cos (t * Z ω) = (cis (t * Z ω)).re
    unfold cis; rw [Complex.exp_ofReal_mul_I_re]
  have hFi : ∀ n, Integrable (F n) P := fun n =>
    (((integrable_const 1).sub (hcos _)).const_mul 2).mul_const _
  have hle : ∀ n, ∫ ω, F n ω ∂P ≤ ∫ ω, V ω ∂P := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : ∫ ω, F n ω ∂P =
        ∫ ω, 2 * (1 - Real.exp (-((((n : ℝ) + 1)⁻¹) ^ 2 * V ω) / 2)) * ((n : ℝ) + 1) ^ 2 ∂P := by
      show ∫ ω, 2 * (1 - Real.cos _) * _ ∂P = _
      rw [integral_mul_const, integral_mul_const, integral_const_mul, integral_const_mul,
        integral_sub (integrable_const 1) (hcos _), integral_sub (integrable_const 1) (hexp _), hre]
    rw [h1]
    refine integral_mono ((((integrable_const 1).sub (hexp _)).const_mul 2).mul_const _) hV fun ω => ?_
    show 2 * (1 - Real.exp (-((((n : ℝ) + 1)⁻¹) ^ 2 * V ω) / 2)) * ((n : ℝ) + 1) ^ 2 ≤ V ω
    have h2 := Real.add_one_le_exp (-((((n : ℝ) + 1)⁻¹) ^ 2 * V ω) / 2)
    have h3 : 2 * (1 - Real.exp (-((((n : ℝ) + 1)⁻¹) ^ 2 * V ω) / 2)) ≤
        (((n : ℝ) + 1)⁻¹) ^ 2 * V ω := by linarith
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
    field_simp
  have hV1 : 0 ≤ ∫ ω, V ω ∂P := integral_nonneg hV0
  have hlin : ∫⁻ ω, ENNReal.ofReal (Z ω ^ 2) ∂P ≤ ENNReal.ofReal (∫ ω, V ω ∂P) := by
    have h1 : ∀ ω, ENNReal.ofReal (Z ω ^ 2) = liminf (fun n => ENNReal.ofReal (F n ω)) atTop :=
      fun ω => ((ENNReal.continuous_ofReal.tendsto _).comp (cos_limit (Z ω))).liminf_eq.symm
    simp only [h1]
    refine (lintegral_liminf_le fun n => (hFm n).ennreal_ofReal).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (ae_of_all _ (hF0 n))]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hi : Integrable (fun ω => Z ω ^ 2) P := by
    refine ⟨(hZ.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => sq_nonneg _)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hZ.aestronglyMeasurable).2 hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => sq_nonneg _)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hV1).1 hlin

/-- The first moment is bounded by the variance. -/
theorem first_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) : ∫ ω, ‖Z ω‖ ∂P ≤ √(∫ ω, Z ω ^ 2 ∂P) := by
  have hi : Integrable (fun ω => ‖Z ω‖) P := (hZ.integrable one_le_two).norm
  have hs : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
  set m := ∫ ω, ‖Z ω‖ ∂P
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : 0 ≤ ∫ ω, (‖Z ω‖ - m) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h2 : ∀ ω, (‖Z ω‖ - m) ^ 2 = Z ω ^ 2 - 2 * m * ‖Z ω‖ + m ^ 2 := fun ω => by
    rw [sub_sq, Real.norm_eq_abs, sq_abs]; ring
  simp only [h2] at h1
  have h3 : ∫ ω, (Z ω ^ 2 - 2 * m * ‖Z ω‖ + m ^ 2) ∂P =
      (∫ ω, Z ω ^ 2 ∂P) - 2 * m * m + m ^ 2 := by
    rw [integral_add (f := fun ω => Z ω ^ 2 - 2 * m * ‖Z ω‖) (hs.sub (hi.const_mul _))
      (integrable_const _), integral_sub hs (hi.const_mul _), integral_const_mul]
    simp [m]
  rw [h3] at h1
  nlinarith

end CriticalFK.P1134
