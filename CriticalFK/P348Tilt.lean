import CriticalFK.P348Moment

/-! P348: the law of the noise of one scale, its critical tilt, and small events under the tilt. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348.Env
open MoT.S03S2
variable (e : Env)

/-- The noise: the two coarse parts and the seeds of the scale. -/
abbrev Z := (Fld e.D × Fld e.D) × Seeds

def nu : Measure e.Z := (((S01.diskLaw 0 e.ϱ).map e.w).prod ((S01.diskLaw 0 e.ϱ).map e.w)).prod seedLaw

/-- The weight of the tilt. -/
def wt (z : e.Z) : ℝ := Real.exp (2 * e.a z.1.1 - 2 * e.T)

def nuT : Measure e.Z := e.nu.withDensity fun z => ENNReal.ofReal (e.wt z)

theorem prob_w : IsProbabilityMeasure ((S01.diskLaw 0 e.ϱ).map e.w) := by
  have := P53.disk_probability 0 e.hϱ
  exact (Measure.isProbabilityMeasure_map_iff e.patch.mw.aemeasurable).2 inferInstance

instance : IsProbabilityMeasure e.nu := by
  have := e.prob_w
  unfold nu; infer_instance

theorem mp_pair : MeasurePreserving (fun p : Fld e.D × Fld e.D => (e.w p.1, e.w p.2)) ((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ))
    (((S01.diskLaw 0 e.ϱ).map e.w).prod ((S01.diskLaw 0 e.ϱ).map e.w)) := by
  have := P53.disk_probability 0 e.hϱ
  exact ⟨(e.patch.mw.comp measurable_fst).prodMk (e.patch.mw.comp measurable_snd),
    (Measure.map_prod_map _ _ e.patch.mw e.patch.mw).symm⟩

/-- Means of functions of the two coarse parts. -/
theorem lint_nu {f : Fld e.D × Fld e.D → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z.1 ∂e.nu = ∫⁻ p, f (e.w p.1, e.w p.2) ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) := by
  have := e.prob_w
  have h1 : MeasurePreserving (Prod.fst : e.Z → _) e.nu _ := measurePreserving_fst
  rw [h1.lintegral_comp hf, ← e.mp_pair.lintegral_comp hf]

theorem measurable_wt : Measurable e.wt :=
  (((e.measurable_a.comp (measurable_fst.comp measurable_fst)).const_mul 2).sub_const _).exp

/-- **The noise under the tilt.** -/
theorem noise {M' : ℝ → ℝ} (hM0 : ∀ t, 0 ≤ M' t) (hM : ∀ t, 0 ≤ t → ∀ Vs, e.Off Vs →
      ∫⁻ p, ENNReal.ofReal (Real.exp (t * e.Nf Vs (e.w p.1, e.w p.2))) ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) ≤
        ENNReal.ofReal (M' t)) {Vs : Finset ℂ} (hV : e.Off Vs) :
    Noise e.nuT e.T (fun s => M' (s + 2)) (fun z => 2 * e.T - e.a z.1.1) (fun z => e.Nf Vs z.1) := by
  have := e.prob_w
  have ma : Measurable fun z : e.Z => e.a z.1.1 := e.measurable_a.comp (measurable_fst.comp measurable_fst)
  have mN : Measurable fun z : e.Z => e.Nf Vs z.1 := (e.measurable_Nf Vs).comp measurable_fst
  have law0 : e.nu.map (fun z => e.a z.1.1) = gaussianReal 0 e.T := by
    have h1 : MeasurePreserving (Prod.fst : e.Z → _) e.nu _ := measurePreserving_fst
    have h2 : MeasurePreserving (Prod.fst : Fld e.D × Fld e.D → _)
      (((S01.diskLaw 0 e.ϱ).map e.w).prod ((S01.diskLaw 0 e.ϱ).map e.w)) _ := measurePreserving_fst
    rw [show (fun z : e.Z => e.a z.1.1) = e.a ∘ (Prod.fst ∘ Prod.fst) from rfl,
      ← Measure.map_map e.measurable_a (measurable_fst.comp measurable_fst), (h2.comp h1).map_eq,
      Measure.map_map e.measurable_a e.patch.mw]
    exact e.law_a
  have law1 : e.nuT.map (fun z => e.a z.1.1) =
      (gaussianReal 0 e.T).withDensity fun x => ENNReal.ofReal (Real.exp (2 * x - 2 * e.T)) := by
    rw [← law0]
    exact map_density ma (f := fun x => ENNReal.ofReal (Real.exp (2 * x - 2 * e.T))) (by fun_prop)
  have law : e.nuT.map (fun z => 2 * (e.T : ℝ) - e.a z.1.1) = gaussianReal 0 e.T := by
    rw [← gauss_tilt e.T_pos.ne', ← law1, Measure.map_map (by fun_prop) ma]; rfl
  have mξ : Measurable fun z : e.Z => 2 * (e.T : ℝ) - e.a z.1.1 := ma.const_sub _
  have hsum : ∀ p, 0 ≤ ∑ v ∈ Vs, |quantumCircle (p : Fld e.D × Fld e.D).1 v e.Ro| := fun p => Finset.sum_nonneg fun v _ => abs_nonneg _
  have hle : ∀ p, |e.a (p : Fld e.D × Fld e.D).1| + 2 * e.T ≤ e.Nf Vs p := fun p => by
    unfold Nf
    linarith [e.patch.Y0 p.1, e.patch.Y0 p.2, hsum p]
  have hT := e.T.2
  have key : ∀ s, 0 ≤ s → ∫⁻ z, ENNReal.ofReal (Real.exp (s * e.Nf Vs z.1)) ∂e.nuT ≤ ENNReal.ofReal (M' (s + 2)) := fun s hs => by
    have mf : Measurable fun z : e.Z => ENNReal.ofReal (Real.exp (s * e.Nf Vs z.1)) := ((mN.const_mul s).exp).ennreal_ofReal
    rw [nuT, lintegral_withDensity_eq_lintegral_mul _ e.measurable_wt.ennreal_ofReal mf]
    refine le_trans (lintegral_mono fun z => ?_) ((e.lint_nu (((e.measurable_Nf Vs).const_mul (s + 2)).exp.ennreal_ofReal)).le.trans
      (hM (s + 2) (by linarith) Vs hV))
    rw [Pi.mul_apply, wt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := hle z.1; have := le_abs_self (e.a z.1.1)
    have hT' : (0 : ℝ) ≤ e.T := hT
    linarith
  have hint : ∀ s : ℝ, 0 ≤ s → _ := fun s hs => int_of_lint (μ := e.nuT) (f := fun z => Real.exp (s * e.Nf Vs z.1))
    ((mN.const_mul s).exp) (fun _ => (Real.exp_pos _).le) (hM0 (s + 2)) (key s hs)
  refine ⟨⟨?_⟩, mξ, mN, law, fun z => ?_, fun s hs => (hint s hs).1, fun s hs => (hint s hs).2⟩
  · have h1 := congrArg (fun μ : Measure ℝ => μ univ) law
    simp only [Measure.map_apply mξ MeasurableSet.univ, preimage_univ, measure_univ] at h1
    exact h1
  · refine le_trans ?_ (hle z.1)
    refine (abs_sub _ _).trans ?_
    have hT' : (0 : ℝ) ≤ e.T := hT
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * e.T)]; linarith

/-- Events which are rare for the noise are rare under the tilt. -/
theorem tilt_small {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ φ : Set e.Z, MeasurableSet φ → e.nu φ ≤ δ → e.nuT.real φ ≤ ε := by
  obtain ⟨M', hM0, hM⟩ := e.moment
  set K : ℝ := M' 4 + 1
  have hK : 0 < K := by have := hM0 4; positivity
  set c : ℝ := ε / (2 * K) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨ENNReal.ofReal (c * (ε / 2)), (ENNReal.ofReal_pos.2 (by positivity)).ne', fun φ hφ h => ?_⟩
  have hV : e.Off ∅ := ⟨by simp, by simp⟩
  have h4 : ∫⁻ z, ENNReal.ofReal (e.wt z ^ 2) ∂e.nu ≤ ENNReal.ofReal K := by
    refine le_trans (lintegral_mono fun z => ?_) ((e.lint_nu (((e.measurable_Nf ∅).const_mul 4).exp.ennreal_ofReal)).le.trans
      ((hM 4 (by norm_num) ∅ hV).trans (ENNReal.ofReal_le_ofReal (by linarith))))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [wt, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have := e.patch.Y0 z.1.1; have := e.patch.Y0 z.1.2; have := le_abs_self (e.a z.1.1); have := abs_nonneg (e.a z.1.1)
    have hT' : (0 : ℝ) ≤ e.T := e.T.2
    simp only [Nf, Finset.sum_empty]; push_cast; linarith
  have h5 : e.nuT φ ≤ ENNReal.ofReal ε := by
    rw [nuT, withDensity_apply _ hφ, ← lintegral_indicator hφ]
    have hpt : ∀ z, φ.indicator (fun z => ENNReal.ofReal (e.wt z)) z ≤
        ENNReal.ofReal c * ENNReal.ofReal (e.wt z ^ 2) + φ.indicator (fun _ => ENNReal.ofReal c⁻¹) z := fun z => by
      by_cases hz : z ∈ φ
      · rw [indicator_of_mem hz, indicator_of_mem hz, ← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 0 ≤ c * (e.wt z - c⁻¹) ^ 2 := by positivity
        have h2 : c * (e.wt z - c⁻¹) ^ 2 = c * e.wt z ^ 2 - 2 * e.wt z + c⁻¹ := by field_simp; ring
        have h3 : 0 < e.wt z := Real.exp_pos _
        linarith
      · rw [indicator_of_notMem hz]; exact zero_le
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left ((e.measurable_wt.pow_const 2).ennreal_ofReal.const_mul _),
      lintegral_const_mul _ ((e.measurable_wt.pow_const 2).ennreal_ofReal), lintegral_indicator_const hφ]
    refine (add_le_add (mul_le_mul_right h4 _) (mul_le_mul_right h _)).trans ?_
    rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hc]; field_simp; ring
  exact ENNReal.toReal_le_of_le_ofReal hε.le h5

end CriticalFK.P348.Env
