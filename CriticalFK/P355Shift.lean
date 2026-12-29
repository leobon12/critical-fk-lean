import CriticalFK.P355Slab
import CriticalFK.P355Limit
import CriticalFK.P355Energy

/-! P355: the Cameron–Martin shift of the slab law by a limit of smooth shifts in the Dirichlet norm: `L²` limit of the densities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P355
open MoT.S03F1

theorem cis_split (x : ℝ) : cis x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [cis_eq, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

section
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}

/-- The character of a law with a density in `L²`. -/
theorem char_density [IsProbabilityMeasure Q] {G : Ω → ℝ} (hG : MemLp G 2 Q) (h0 : ∀ᵐ ω ∂Q, 0 ≤ G ω) {X : Ω → ℝ} (hX : Measurable X) :
    ∫ ω, cis (X ω) ∂(Q.withDensity fun ω => ENNReal.ofReal (G ω)) =
      ((∫ ω, Real.cos (X ω) * G ω ∂Q : ℝ) : ℂ) + ((∫ ω, Real.sin (X ω) * G ω ∂Q : ℝ) : ℂ) * Complex.I := by
  have iG : Integrable G Q := hG.integrable (by norm_num)
  have i1 : Integrable (fun ω => Real.cos (X ω) * G ω) Q :=
    iG.bdd_mul (c := 1) (Real.measurable_cos.comp hX).aestronglyMeasurable (ae_of_all _ fun ω => Real.abs_cos_le_one _)
  have i2 : Integrable (fun ω => Real.sin (X ω) * G ω) Q :=
    iG.bdd_mul (c := 1) (Real.measurable_sin.comp hX).aestronglyMeasurable (ae_of_all _ fun ω => Real.abs_sin_le_one _)
  have e1 : ((∫ ω, Real.cos (X ω) * G ω ∂Q : ℝ) : ℂ) = ∫ ω, ((Real.cos (X ω) * G ω : ℝ) : ℂ) ∂Q := (integral_ofReal (𝕜 := ℂ)).symm
  have e2 : ((∫ ω, Real.sin (X ω) * G ω ∂Q : ℝ) : ℂ) = ∫ ω, ((Real.sin (X ω) * G ω : ℝ) : ℂ) ∂Q := (integral_ofReal (𝕜 := ℂ)).symm
  have i3 : Integrable (fun ω => ((Real.cos (X ω) * G ω : ℝ) : ℂ)) Q := i1.ofReal
  have i4 : Integrable (fun ω => ((Real.sin (X ω) * G ω : ℝ) : ℂ) * Complex.I) Q := i2.ofReal.mul_const _
  rw [integral_withDensity_eq_integral_toReal_smul₀ iG.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    e1, e2, ← integral_mul_const, ← integral_add i3 i4]
  refine integral_congr_ae ?_
  filter_upwards [h0] with ω hω
  rw [ENNReal.toReal_ofReal hω, cis_split, Complex.real_smul]
  push_cast; ring

/-- Cauchy–Schwarz. -/
theorem cs_sq {u v : Ω → ℝ} (hu : MemLp u 2 Q) (hv : MemLp v 2 Q) :
    (∫ ω, u ω * v ω ∂Q) ^ 2 ≤ (∫ ω, u ω * u ω ∂Q) * ∫ ω, v ω * v ω ∂Q := by
  rw [← inner_toLp hu hv, ← inner_toLp hu hu, ← inner_toLp hv hv, pow_two]
  exact real_inner_mul_inner_self_le _ _

end

theorem memLp_smooth {U : Window} {g : ℂ → ℝ} (hg : S16.smoothInteriorShift U g) : MemLp g 2 volume :=
  hg.1.continuous.memLp_of_hasCompactSupport hg.2.1

theorem memLp_test {U : Window} (φ : Test U) : MemLp (φ : ℂ → ℝ) 2 volume :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem loc_L2 {f : ℂ → ℝ} (hf : MemLp f 2 volume) (W : Window) : LocallyIntegrableOn f (points W) :=
  (hf.locallyIntegrable (by norm_num)).locallyIntegrableOn _

/-- Convergence in `L²` gives convergence of the pairings with a test. -/
theorem test_limit {U W : Window} {f : ℂ → ℝ} (hf : MemLp f 2 volume) {g : ℕ → ℂ → ℝ} (hg : ∀ n, S16.smoothInteriorShift U (g n))
    (h : Tendsto (fun n => ∫ z, |g n z - f z| ^ 2) atTop (𝓝 0)) (φ : Test W) :
    Tendsto (fun n => ∫ z, g n z * φ z) atTop (𝓝 (∫ z, f z * φ z)) := by
  have h1 : ∀ n, (∫ z, g n z * φ z) - (∫ z, f z * φ z) = ∫ z, (g n z - f z) * φ z := fun n => by
    rw [← integral_sub (MoT.S03S2.int_test (loc_L2 (memLp_smooth (hg n)) W) φ) (MoT.S03S2.int_test (loc_L2 hf W) φ)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [sub_mul]
  have h2 : Tendsto (fun n => (∫ z, |g n z - f z| ^ 2) * ∫ z, φ z * φ z) atTop (𝓝 0) := by simpa using h.mul_const (∫ z, φ z * φ z)
  have h3 : Tendsto (fun n => ((∫ z, g n z * φ z) - ∫ z, f z * φ z) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_) h2
    rw [h1]
    refine (cs_sq ((memLp_smooth (hg n)).sub hf) (memLp_test φ)).trans (le_of_eq ?_)
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply, sq_abs]; ring
  have h4 : Tendsto (fun n => |(∫ z, g n z * φ z) - ∫ z, f z * φ z|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h3
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using this
  exact tendsto_iff_dist_tendsto_zero.2 h4

theorem add_eval {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points deletedPlane)) (h : S01.CylinderField) (φ : Test deletedPlane) :
    S16.addCylinder f h φ = h φ + ∫ z, f z * φ z := by
  rw [← MoT.S03S2.reg_apply hf φ]; rfl

/-- The character of the shifted law. -/
theorem char_shift (Q : Measure S01.CylinderField) {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points deletedPlane)) (φ : Test deletedPlane) :
    ∫ h, cis (h φ) ∂(Q.map (S16.addCylinder f)) = (∫ h, cis (h φ) ∂Q) * cis (∫ z, f z * φ z) := by
  have mc : Measurable fun h : S01.CylinderField => cis (h φ) := continuous_cis.measurable.comp (measurable_eval φ)
  rw [integral_map (measurable_shift f).aemeasurable mc.aestronglyMeasurable, ← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  simp only [add_eval hf, MoT.S03F3.cis_add]

/-- **The Hilbert-space shift of the slab law.** -/
theorem slab_shift_ac {m K : ℝ} (hm : 0 < m) {ends : Measure (ℝ × ℝ)} [IsProbabilityMeasure ends]
    (he : ∀ᵐ xy ∂ends, xy.1 < K ∧ xy.2 < K) {U : Window} (hU : points U ⊆ points (S01.slabWindow (-m) m)) {f : ℂ → ℝ}
    (hf : S16.DirichletShift U f) : (S16.slabSampler m K ends).map (S16.addCylinder f) ≪ S16.slabSampler m K ends := by
  obtain ⟨-, hf2, -, g, hg, hlim, hE, hc⟩ := hf
  have hs : ∀ n, S16.smoothInteriorShift (S01.slabWindow (-m) m) (g n) := fun n => smooth_mono hU (hg n)
  have hd : points (S01.slabWindow (-m) m) ⊆ points deletedPlane := fun z hz => by
    rw [P354.points_slab] at hz; exact (P50.mem_deleted z).2 hz.1
  set Q := S16.slabSampler m K ends with hQ
  have hP : IsProbabilityMeasure Q := prob_sampler hm he
  have H := fun {k : ℂ → ℝ} (hk : S16.smoothInteriorShift (S01.slabWindow (-m) m) k) => P354.SlabGaussianFormula_of m K ends k hm he hk
  let D : ℕ → S01.CylinderField → ℝ := fun n h => Real.exp (S16.dirichletPairing (g n) h - S16.shiftEnergy (g n) / 2)
  have hprod : ∀ n k h, D n h * D k h = Real.exp (1 * S16.dirichletPairing (fun z => g n z + g k z) h) *
      Real.exp (-(S16.shiftEnergy (g n) + S16.shiftEnergy (g k)) / 2) := fun n k h => by
    simp only [D]
    rw [← Real.exp_add, ← Real.exp_add, pairing_add hd (hs n) (hs k)]; congr 1; ring
  have mom := fun n k => exp_moment (H (smooth_add (hs n) (hs k))).2.1 (H (smooth_add (hs n) (hs k))).2.2.1
    (H (smooth_add (hs n) (hs k))).2.2.2.1 1
  have hmD : ∀ n, Measurable (D n) := fun n => Real.measurable_exp.comp ((H (hs n)).2.2.1.sub_const _)
  have hDL : ∀ n, MemLp (D n) 2 Q := fun n => by
    refine (memLp_two_iff_integrable_sq (hmD n).aestronglyMeasurable).2 ?_
    simp only [pow_two, hprod]
    exact (mom n n).1.mul_const _
  have hDD : ∀ n k, ∫ h, D n h * D k h ∂Q = Real.exp ((S16.shiftEnergy (g n) + S16.shiftEnergy (g k) -
      S16.shiftEnergy fun z => g n z - g k z) / 2) := fun n k => by
    simp only [hprod]
    rw [integral_mul_const, (mom n k).2, ← Real.exp_add, energy_add (hs n) (hs k)]; congr 1; ring
  obtain ⟨G, hG, hG0, hGl⟩ := density_limit hDL (fun n h => (Real.exp_pos _).le) hDD (fun n => energy_sub_self _)
    (fun n k => P354.shiftEnergy_nonneg _) hE hc
  have hfin : IsFiniteMeasure (Q.withDensity fun h => ENNReal.ofReal (G h)) :=
    isFiniteMeasure_withDensity_ofReal (hG.integrable (by norm_num)).2
  have hfin2 : IsFiniteMeasure (Q.map (S16.addCylinder f)) := inferInstance
  have e : Q.map (S16.addCylinder f) = Q.withDensity fun h => ENNReal.ofReal (G h) := by
    refine fld_law_ext fun φ => ?_
    have mφ : Measurable fun h : S01.CylinderField => h φ := measurable_eval φ
    rw [char_shift Q (loc_L2 hf2 _), char_density hG hG0 mφ]
    have t1 : Tendsto (fun n => (∫ h, cis (h φ) ∂Q) * cis (∫ z, g n z * φ z)) atTop
        (𝓝 ((∫ h, cis (h φ) ∂Q) * cis (∫ z, f z * φ z))) :=
      ((continuous_cis.tendsto _).comp (test_limit hf2 hg hlim φ)).const_mul _
    have bc : MemLp (fun h : S01.CylinderField => Real.cos (h φ)) 2 Q :=
      MemLp.of_bound (Real.measurable_cos.comp mφ).aestronglyMeasurable 1 (ae_of_all _ fun h => Real.abs_cos_le_one _)
    have bs : MemLp (fun h : S01.CylinderField => Real.sin (h φ)) 2 Q :=
      MemLp.of_bound (Real.measurable_sin.comp mφ).aestronglyMeasurable 1 (ae_of_all _ fun h => Real.abs_sin_le_one _)
    have t2 := ((Complex.continuous_ofReal.tendsto _).comp (hGl _ bc)).add
      (((Complex.continuous_ofReal.tendsto _).comp (hGl _ bs)).mul_const Complex.I)
    refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
    have h1 := char_density (hDL n) (ae_of_all _ fun h => (Real.exp_pos _).le) mφ
    have h2 : Q.map (S16.addCylinder (g n)) = Q.withDensity fun h => ENNReal.ofReal (D n h) := (H (hs n)).2.2.2.2.1
    rw [← h2, char_shift Q (loc_L2 (memLp_smooth (hg n)) _)] at h1
    exact h1.symm
  rw [e]
  exact withDensity_absolutelyContinuous _ _

end CriticalFK.P355
