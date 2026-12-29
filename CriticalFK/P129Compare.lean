import CriticalFK.P129Series

/-! P129. **Comparison of two Gaussian fields.** If the covariance kernels differ by a series
`∑ ± aᵢ² eᵢ(z) eᵢ(w)` with `|eᵢ| ≤ 1` and `∑ aᵢ < ∞`, then each field plus an independent random
continuous function has the same law as the other one plus another such function; the sup of these
functions has all exponential moments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P129

/-- The data of a signed expansion of a kernel on a window. -/
structure Expn (V : Window) (ι : Type) where
  a : ι → ℝ
  s : ι → Bool
  e : ι → ℂ → ℝ
  nonneg : ∀ i, 0 ≤ a i
  summ : Summable a
  cont : ∀ i, ContinuousOn (e i) (points V)
  bdd : ∀ i, ∀ z ∈ points V, |e i z| ≤ 1

namespace Expn
variable {V : Window} {ι : Type} (E : Expn V ι)

def sgn (i : ι) : ℝ := if E.s i then 1 else -1

/-- The kernel of the expansion. -/
def ker (z w : ℂ) : ℝ := ∑' i, E.sgn i * E.a i ^ 2 * (E.e i z * E.e i w)

/-- The coefficients with one sign. -/
def co (b : Bool) (i : ι) : ℝ := if E.s i = b then E.a i else 0

theorem co_nonneg (b : Bool) (i : ι) : 0 ≤ E.co b i := by
  unfold co; split_ifs; exacts [E.nonneg i, le_rfl]

theorem co_le (b : Bool) (i : ι) : E.co b i ≤ E.a i := by
  unfold co; split_ifs; exacts [le_rfl, E.nonneg i]

/-- The random continuous function with the coefficients of one sign. -/
def fn (b : Bool) (x : ι → ℝ) (z : ℂ) : ℝ :=
  if Summable (fun i => E.a i * |x i|) then ∑' i, E.co b i * x i * E.e i z else 0

theorem term_le (b : Bool) (x : ι → ℝ) {z : ℂ} (hz : z ∈ points V) (i : ι) :
    ‖E.co b i * x i * E.e i z‖ ≤ E.a i * |x i| := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (E.co_nonneg b i)]
  have h1 := mul_le_mul_of_nonneg_right (E.co_le b i) (abs_nonneg (x i))
  exact (mul_le_of_le_one_right (mul_nonneg (E.co_nonneg b i) (abs_nonneg _)) (E.bdd i z hz)).trans h1

theorem fn_cont (b : Bool) (x : ι → ℝ) : ContinuousOn (E.fn b x) (points V) := by
  unfold fn
  split_ifs with h
  · exact continuousOn_tsum (fun i => continuousOn_const.mul (E.cont i)) h
      fun i z hz => E.term_le b x hz i
  · exact continuousOn_const

theorem fn_le (b : Bool) (x : ι → ℝ) {z : ℂ} (hz : z ∈ points V) : |E.fn b x z| ≤ tot E.a x := by
  unfold fn
  split_ifs with h
  · rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded h.hasSum fun i => E.term_le b x hz i
  · rw [abs_zero]
    exact tsum_nonneg fun i => mul_nonneg (E.nonneg i) (abs_nonneg _)

theorem fn_meas [Countable ι] (b : Bool) {z : ℂ} (hz : z ∈ points V) :
    Measurable fun x => E.fn b x z := by
  have hS : MeasurableSet {x : ι → ℝ | Summable fun i => E.a i * |x i|} := by
    have : {x : ι → ℝ | Summable fun i => E.a i * |x i|} =
        {x | ∑' i, ENNReal.ofReal (E.a i * |x i|) ≠ ⊤} := by
      ext x
      refine ⟨fun h => h.tsum_ofReal_ne_top, fun h => ?_⟩
      exact (ENNReal.summable_toReal h).congr fun i =>
        ENNReal.toReal_ofReal (mul_nonneg (E.nonneg i) (abs_nonneg _))
    rw [this]
    exact (measurableSet_singleton ⊤).compl.preimage
      (Measurable.tsum fun i => by fun_prop)
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset ι))
    (f := fun (s : Finset ι) (x : ι → ℝ) =>
      if Summable (fun i => E.a i * |x i|) then ∑ i ∈ s, E.co b i * x i * E.e i z else 0)
    (fun s => Measurable.ite hS (by fun_prop) measurable_const) ?_
  refine tendsto_pi_nhds.2 fun x => ?_
  unfold fn
  split_ifs with h
  · exact (Summable.of_norm_bounded h fun i => E.term_le b x hz i).hasSum
  · exact tendsto_const_nhds

/-- The coefficient of a test function. -/
def cf (φ : Test V) (i : ι) : ℝ := ∫ z, E.e i z * φ z

theorem int_e (φ : Test V) (i : ι) : Integrable fun z => E.e i z * φ z :=
  S03S2.int_test (S03S2.loc_cont (E.cont i)) φ

theorem norm_e_le (φ : Test V) (i : ι) (z : ℂ) : ‖E.e i z * φ z‖ ≤ ‖φ z‖ := by
  by_cases hz : z ∈ points V
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (E.bdd i z hz)
  · rw [S03F1.test_off φ hz]; simp

theorem cf_le (φ : Test V) (i : ι) : |E.cf φ i| ≤ ∫ z, ‖φ z‖ :=
  (norm_integral_le_integral_norm _).trans
    (integral_mono (E.int_e φ i).norm (S03F1.integrable_test φ).norm (E.norm_e_le φ i))

theorem fn_eval [Countable ι] (b : Bool) {x : ι → ℝ} (hx : Summable fun i => E.a i * |x i|) (φ : Test V) :
    regular V (E.fn b x) φ = ∑' i, E.co b i * E.cf φ i * x i := by
  rw [S03S2.reg_apply (S03S2.loc_cont (E.fn_cont b x))]
  have e1 : ∀ z, E.fn b x z * φ z = ∑' i, E.co b i * x i * (E.e i z * φ z) := fun z => by
    unfold fn
    rw [ite_eq_left hx, ← tsum_mul_right]
    exact tsum_congr fun i => by ring
  simp only [e1]
  rw [← integral_tsum_of_summable_integral_norm (fun i => (E.int_e φ i).const_mul _)]
  · refine tsum_congr fun i => ?_
    rw [integral_const_mul]; unfold cf; ring
  · refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) (fun i => ?_)
      (hx.mul_right (∫ z, ‖φ z‖))
    simp only [norm_mul (E.co b i * x i)]
    rw [integral_const_mul]
    refine mul_le_mul ?_ (integral_mono (E.int_e φ i).norm (S03F1.integrable_test φ).norm (E.norm_e_le φ i))
      (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg (E.nonneg i) (abs_nonneg _))
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (E.co_nonneg b i)]
    exact mul_le_mul_of_nonneg_right (E.co_le b i) (abs_nonneg _)

theorem summ_co (b : Bool) (φ : Test V) : Summable fun i => |E.co b i * E.cf φ i| := by
  refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_) (E.summ.mul_right (∫ z, ‖φ z‖))
  rw [abs_mul, abs_of_nonneg (E.co_nonneg b i)]
  exact mul_le_mul (E.co_le b i) (E.cf_le φ i) (abs_nonneg _) (E.nonneg i)

theorem fn_char [Countable ι] (b : Bool) (φ : Test V) :
    ∫ x, cis (regular V (E.fn b x) φ) ∂noise ι = charGaussian 0 (∑' i, (E.co b i * E.cf φ i) ^ 2) := by
  rw [← char_series (E.summ_co b φ)]
  refine integral_congr_ae ?_
  filter_upwards [ae_summable E.nonneg E.summ] with x hx
  simp only [E.fn_eval b hx φ]

theorem reg_meas [Countable ι] (b : Bool) : Measurable fun x => regular V (E.fn b x) := by
  classical
  have e : ∀ x, regular V (E.fn b x) = regular V (fun z => if z ∈ points V then E.fn b x z else 0) :=
    fun x => S03S2.reg_congr fun z hz => by simp only [hz, ite_true]
  simp only [e]
  refine S03S2.meas_reg_cont (fun z => ?_) fun x => (E.fn_cont b x).congr fun z hz => by simp only [hz, ite_true]
  by_cases hz : z ∈ points V
  · simpa only [hz, ite_true] using E.fn_meas b hz
  · simpa only [hz, ite_false] using measurable_const

theorem summ_sq : Summable fun i => E.a i ^ 2 := by
  obtain ⟨M, hM⟩ := E.summ.tendsto_cofinite_zero.bddAbove_range_of_cofinite
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (E.summ.mul_left M)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hM ⟨i, rfl⟩) (E.nonneg i)

theorem abs_sgn (i : ι) : |E.sgn i| = 1 := by unfold sgn; split_ifs <;> simp

/-- The kernel of an expansion, tested. -/
theorem ker_pair [Countable ι] (φ : Test V) :
    Integrable (fun p : ℂ × ℂ => E.ker p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume) ∧
    ∫ p : ℂ × ℂ, E.ker p.1 p.2 * φ p.1 * φ p.2 ∂(volume.prod volume) =
      ∑' i, E.sgn i * E.a i ^ 2 * E.cf φ i ^ 2 := by
  let F : ι → ℂ × ℂ → ℝ := fun i p => E.sgn i * E.a i ^ 2 * ((E.e i p.1 * φ p.1) * (E.e i p.2 * φ p.2))
  have hF : ∀ i, Integrable (F i) (volume.prod volume) := fun i =>
    ((E.int_e φ i).mul_prod (E.int_e φ i)).const_mul _
  have hφ : Integrable (fun p : ℂ × ℂ => ‖φ p.1‖ * ‖φ p.2‖) (volume.prod volume) :=
    (S03F1.integrable_test φ).norm.mul_prod (S03F1.integrable_test φ).norm
  have hb : ∀ i p, ‖F i p‖ ≤ E.a i ^ 2 * (‖φ p.1‖ * ‖φ p.2‖) := fun i p => by
    simp only [F]
    rw [norm_mul, norm_mul, norm_mul (E.e i p.1 * φ p.1), Real.norm_eq_abs (E.sgn i), E.abs_sgn, one_mul,
      Real.norm_eq_abs (E.a i ^ 2), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (E.norm_e_le φ i _) (E.norm_e_le φ i _) (norm_nonneg _)
      (norm_nonneg _)) (sq_nonneg _)
  have hs : ∀ p : ℂ × ℂ, HasSum (fun i => F i p) (E.ker p.1 p.2 * φ p.1 * φ p.2) := fun p => by
    have e : E.ker p.1 p.2 * φ p.1 * φ p.2 = ∑' i, F i p := by
      unfold ker
      rw [mul_assoc, ← tsum_mul_right]
      exact tsum_congr fun i => by simp only [F]; ring
    rw [e]
    exact (Summable.of_norm_bounded (E.summ_sq.mul_right _) fun i => hb i p).hasSum
  have hI : Integrable (fun p : ℂ × ℂ => E.ker p.1 p.2 * φ p.1 * φ p.2) (volume.prod volume) := by
    refine Integrable.mono' (hφ.const_mul (∑' i, E.a i ^ 2)) ?_ (ae_of_all _ fun p => ?_)
    · exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
        (fun s => (integrable_finsetSum s fun i _ => hF i).aestronglyMeasurable)
        (ae_of_all _ fun p => hs p)
    · rw [← (hs p).tsum_eq, ← tsum_mul_right]
      exact tsum_of_norm_bounded (E.summ_sq.mul_right _).hasSum fun i => hb i p
  refine ⟨hI, ?_⟩
  have h1 := integral_tsum_of_summable_integral_norm hF
    (Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      (fun i => (integral_mono (hF i).norm (hφ.const_mul _) (hb i)).trans (le_of_eq (integral_const_mul _ _)))
      (E.summ_sq.mul_right _))
  simp only [(hs _).tsum_eq] at h1
  rw [← h1]
  refine tsum_congr fun i => ?_
  simp only [F]
  rw [integral_const_mul, integral_prod_mul (fun z => E.e i z * φ z) fun z => E.e i z * φ z]
  unfold cf; ring

theorem charGaussian_mul (u v : ℝ) : charGaussian 0 u * charGaussian 0 v = charGaussian 0 (u + v) := by
  unfold charGaussian
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **The comparison.** -/
theorem law_eq [Countable ι] {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
    {P₂ : Measure Ω₂} {X₁ : Ω₁ → Fld V} {X₂ : Ω₂ → Fld V} {K₁ K₂ : ℂ → ℂ → ℝ}
    (h1 : S03F1.IsGauss V K₁ P₁ X₁) (h2 : S03F1.IsGauss V K₂ P₂ X₂) (hk : S03F1.Ker V K₂)
    (hK : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K₁ z w = K₂ z w + E.ker z w) :
    (P₁.prod (noise ι)).map (fun p => X₁ p.1 + regular V (E.fn false p.2)) =
      (P₂.prod (noise ι)).map (fun p => X₂ p.1 + regular V (E.fn true p.2)) := by
  have hp1 := h1.prob
  have hp2 := h2.prob
  have hadd : Measurable fun p : Fld V × Fld V => p.1 + p.2 := S03S2.meas_add measurable_fst measurable_snd
  have m1 : AEMeasurable (fun p : Ω₁ × (ι → ℝ) => X₁ p.1 + regular V (E.fn false p.2)) (P₁.prod (noise ι)) :=
    hadd.comp_aemeasurable (h1.meas.comp_fst.prodMk ((E.reg_meas false).comp measurable_snd).aemeasurable)
  have m2 : AEMeasurable (fun p : Ω₂ × (ι → ℝ) => X₂ p.1 + regular V (E.fn true p.2)) (P₂.prod (noise ι)) :=
    hadd.comp_aemeasurable (h2.meas.comp_fst.prodMk ((E.reg_meas true).comp measurable_snd).aemeasurable)
  have := (Measure.isProbabilityMeasure_map_iff m1).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff m2).2 inferInstance
  refine S03F1.fld_law_ext fun φ => ?_
  have mc : Measurable fun g : Fld V => cis (g φ) :=
    S03F1.continuous_cis.measurable.comp (S03F1.measurable_eval φ)
  rw [integral_map m1 mc.aestronglyMeasurable, integral_map m2 mc.aestronglyMeasurable]
  have e : ∀ (a b : Fld V), cis ((a + b) φ) = cis (a φ) * cis (b φ) := fun a b => by
    rw [S03S2.add_app]
    simp only [cis]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun ω => cis (X₁ ω φ)) fun x => cis (regular V (E.fn false x) φ),
    integral_prod_mul (fun ω => cis (X₂ ω φ)) fun x => cis (regular V (E.fn true x) φ),
    h1.char, h2.char, E.fn_char, E.fn_char, charGaussian_mul, charGaussian_mul]
  congr 1
  obtain ⟨hI, hv⟩ := E.ker_pair φ
  have e1 : S03F1.pair K₁ φ φ = S03F1.pair K₂ φ φ + ∑' i, E.sgn i * E.a i ^ 2 * E.cf φ i ^ 2 := by
    rw [S03F1.pair_prod hk, ← hv, ← integral_add (hk.int φ φ) hI]
    refine Eq.trans ?_ (integral_prod _ ((hk.int φ φ).add hI)).symm
    unfold S03F1.pair
    refine integral_congr_ae (ae_of_all _ fun z => integral_congr_ae ?_)
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton z)] with w hw
    show K₁ z w * φ z * φ w = K₂ z w * φ z * φ w + E.ker z w * φ z * φ w
    by_cases hz : z ∈ points V
    · by_cases hw' : w ∈ points V
      · rw [hK z hz w hw' fun h => hw h.symm]; ring
      · rw [S03F1.test_off φ hw']; ring
    · rw [S03F1.test_off φ hz]; ring
  rw [e1, add_assoc]
  congr 1
  have hs : ∀ b, Summable fun i => (E.co b i * E.cf φ i) ^ 2 := fun b => by
    have hB := E.cf_le φ
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_)
      (E.summ_sq.mul_right ((∫ z, ‖φ z‖) ^ 2))
    rw [mul_pow, ← sq_abs (E.cf φ i)]
    exact mul_le_mul (pow_le_pow_left₀ (E.co_nonneg b i) (E.co_le b i) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (hB i) 2) (sq_nonneg _) (sq_nonneg _)
  have hs3 : Summable fun i => E.sgn i * E.a i ^ 2 * E.cf φ i ^ 2 := by
    refine ((hs true).sub (hs false)).congr fun i => ?_
    unfold co sgn; cases E.s i <;> simp <;> ring
  rw [← hs3.tsum_add (hs false)]
  refine tsum_congr fun i => ?_
  unfold co sgn; cases E.s i <;> simp <;> ring

end Expn
end CriticalFK.P129
