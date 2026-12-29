import CriticalFK.P1136Limit
import CriticalFK.P201Window
import Mathlib.Probability.Kernel.CondDistrib

/-! P1136: normalization in the random chart, and a measurable choice of the
distributional mean of a kernel of Gaussian laws. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE.GFF (testIncl restrictDist)
open LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1136
open IGBlueprint.Lib IGBlueprint.Lib.N37_4Fin

variable {U W : Window} {f : ℂ → ℂ}

/-- The centred field in the chart, with the ordinary mean put back. -/
def nrm (U : Window) (hf : IsConformalBijection f (points hWin) (points W)) (g : Fld U) (σ : ℝ)
    (m : ℂ → ℝ) (T : Fld U) : HField :=
  σ • distPullback (U := hWin) (V := W) hf (restrictDist W (T - g)) + regular hWin m

theorem nrm_apply (hf : IsConformalBijection f (points hWin) (points W)) (g : Fld U) (σ : ℝ)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (T : Fld U) (ψ : HTest) :
    nrm U hf g σ m T ψ = σ * (T (up U hf ψ) - g (up U hf ψ)) + ∫ z, m z * ψ z := by
  change σ * (T (up U hf ψ) - g (up U hf ψ)) + regular hWin m ψ = _
  rw [N25_2.regular_apply hm]

theorem mean_smul (m : ℂ → ℝ) (t : ℝ) (ψ : HTest) :
    ∫ z, m z * (t • ψ : HTest) z = t * ∫ z, m z * ψ z := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change m z * (t * ψ z) = t * (m z * ψ z); ring

/-- The normalized field is measurable in the record and the field. -/
theorem measurable_nrm {X : Type} [MeasurableSpace X] {W : X → Window} {f : X → ℂ → ℂ}
    {g : X → Fld U} (hf : ∀ x, IsConformalBijection (f x) (points hWin) (points (W x)))
    (hfm : ∀ z ∈ H, Measurable fun x => f x z) (hWm : Measurable W) (hW : ∀ x, W x ≤ U)
    (hg : Measurable g) (σ : ℝ) {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) :
    Measurable fun p : X × Fld U => nrm U (hf p.1) (g p.1) σ m p.2 := by
  refine measurable_distOn_iff.2 fun ψ => ?_
  simp_rw [nrm_apply _ _ σ hm]
  have hu (z : ℂ) : Measurable fun p : X × Fld U => up U (hf p.1) ψ z :=
    (measurable_up_eval hf hfm hWm hW ψ z).comp measurable_fst
  have h1 := InteractingSLE.RandomTest.measurable_apply_of_forall_measurable
    (measurable_snd : Measurable fun p : X × Fld U => p.2) hu
  have h2 := InteractingSLE.RandomTest.measurable_apply_of_forall_measurable
    (hg.comp measurable_fst : Measurable fun p : X × Fld U => g p.1) hu
  exact ((h1.sub h2).const_mul σ).add_const _

/-- The ordinary field has the ordinary law in the chart. -/
theorem nrm_law (hU : ZBAdmissible U) (hW : W ≤ U)
    (hf : IsConformalBijection f (points hWin) (points W)) {K : Measure (Fld U)}
    [IsProbabilityMeasure K] {g : Fld U} (hK : Gau W K id g) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin))
    (hN : Measurable (nrm U hf g σ m)) : K.map (nrm U hf g σ m) = gffLaw hWin m := by
  refine N27_1Fin.map_eq_gff zbAdmissible_H hm (N26_1Fin.gff_of_char zbAdmissible_H hm hN fun ψ => ?_)
  have hc : greenCov (points W) (up U hf ψ) (up U hf ψ) = greenCov (points hWin) ψ ψ := by
    have h := cov_up hW hf QuantumZipper.isOpen_H subset_rfl ψ
    rw [show f '' QuantumZipper.H = points W from hf.2.image_eq] at h
    exact h
  have h1 := hK (σ • up U hf ψ)
  rw [cov_smul hU hW, hσ, one_mul, hc, map_smul, smul_eq_mul] at h1
  have h2 : ∀ T : Fld U, cis (nrm U hf g σ m T ψ) = cis ((id T) (σ • up U hf ψ)) *
      cis (-(σ * g (up U hf ψ)) + ∫ z, m z * ψ z) := fun T => by
    rw [nrm_apply hf g σ hm, id, map_smul, smul_eq_mul]
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [h2]
  rw [integral_mul_const, h1]
  unfold cis charGaussian
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The test which recognizes Gaussian laws with a given Green form. -/
def good {Z : Type} [MeasurableSpace Z] (L : Kernel Z (Fld U)) (O : Z → Window) : Set Z :=
  {z | ∀ (j : ℕ × ℕ) (q : ℚ), ∫ T, cis ((q : ℝ) * T (distGen U j)) ∂L z =
    charGaussian ((q : ℝ) * ∫ T, T (distGen U j) ∂L z)
      ((q : ℝ) ^ 2 * greenCov (points (O z)) (distGen U j) (distGen U j))}

section Choice
variable {Z : Type} [MeasurableSpace Z] {L : Kernel Z (Fld U)} [IsMarkovKernel L] {O : Z → Window}

theorem gau_mean (hU : ZBAdmissible U) {A : Window} (hA : A ≤ U) {ν : Measure (Fld U)}
    [IsProbabilityMeasure ν] {M : Fld U} (h : Gau A ν id M) (φ : Test U) : ∫ T, T φ ∂ν = M φ := by
  have h1 := dev_mean hU hA measurable_id h φ
  have h2 := (dev_memLp hU hA measurable_id h φ).integrable one_le_two
  have h3 : ∫ T : Fld U, T φ ∂ν = ∫ T, (dev id M φ T + M φ) ∂ν :=
    integral_congr_ae (ae_of_all _ fun T => by unfold dev; simp)
  rw [h3, integral_add h2 (integrable_const _), h1, integral_const, probReal_univ, one_smul, zero_add]

theorem measurable_mean (φ : Test U) : Measurable fun z => ∫ T, T φ ∂L z :=
  (((measurable_distOn_apply φ).comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
    (κ := L)).measurable

theorem measurable_green (hU : S43.BoundedDisk U) (hO : Measurable O) (hOU : ∀ z, O z ≤ U)
    (φ : Test U) : Measurable fun z => greenCov (points (O z)) φ φ := by
  have h := (P201.meas_gv hU.2 φ).comp hO
  have e : (fun z => greenCov (points (O z)) φ φ) =
      (fun W : Window => P201.gv ((W ⊓ U : Window) : Set ℂ) φ) ∘ O := funext fun z => by
    change _ = greenCov ((O z ⊓ U : Window) : Set ℂ) φ φ
    rw [inf_eq_left.2 (hOU z)]; rfl
  rw [e]; exact h

theorem measurableSet_good (hU : S43.BoundedDisk U) (hO : Measurable O) (hOU : ∀ z, O z ≤ U) :
    MeasurableSet (good L O) := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun j => Measurable.forall fun q => ?_)
  refine measurableSet_setOfPred.1 (measurableSet_eq_fun ?_ ?_)
  · have hc : Measurable fun T : Fld U => cis ((q : ℝ) * T (distGen U j)) :=
      N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply _).const_mul _)
    exact ((hc.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right' (κ := L)).measurable
  · have hcont : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
      unfold charGaussian; fun_prop
    exact hcont.measurable.comp (((measurable_mean _).const_mul _).prodMk
      ((measurable_green hU hO hOU _).const_mul _))

theorem good_of_gau (hU : ZBAdmissible U) (hOU : ∀ z, O z ≤ U) {z : Z} {M : Fld U}
    (h : Gau (O z) (L z) id M) : z ∈ good L O := by
  intro j q
  have h1 := h ((q : ℝ) • distGen U j)
  rw [cov_smul hU (hOU z), map_smul, smul_eq_mul] at h1
  rw [gau_mean hU (hOU z) h, ← h1]
  exact integral_congr_ae (ae_of_all _ fun T => by simp)

theorem exists_gau (hU : ZBAdmissible U) (hOU : ∀ z, O z ≤ U) {z : Z} (h : z ∈ good L O) :
    ∃ M : Fld U, Gau (O z) (L z) id M := by
  refine exists_mean_dist hU (hOU z) fun j => ⟨∫ T, T (distGen U j) ∂L z, fun t => ?_⟩
  have h1 : Continuous fun t : ℝ => ∫ T, cis (t * T (distGen U j)) ∂L z := by
    refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) (fun t => ?_)
      (fun t => ae_of_all _ fun T => (Complex.norm_exp_ofReal_mul_I _).le) (integrable_const _)
      (ae_of_all _ fun T => ?_)
    · exact (N27_1Fin.cis_cont.measurable.comp
        ((measurable_distOn_apply _).const_mul _)).aestronglyMeasurable
    · exact N27_1Fin.cis_cont.comp (continuous_id.mul continuous_const)
  have h2 : Continuous fun t : ℝ => charGaussian (t * ∫ T, T (distGen U j) ∂L z)
      (t ^ 2 * greenCov (points (O z)) (distGen U j) (distGen U j)) := by
    unfold charGaussian; fun_prop
  exact congrFun (h1.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) h2
    (by rintro _ ⟨q, rfl⟩; exact h j q)) t

/-- The chosen mean of a kernel. -/
def mch (L : Kernel Z (Fld U)) (O : Z → Window) (z : Z) : Fld U :=
  if h : ∃ M : Fld U, Gau (O z) (L z) id M then h.choose else 0

omit [IsMarkovKernel L] in
theorem mch_gau {z : Z} (h : ∃ M : Fld U, Gau (O z) (L z) id M) : Gau (O z) (L z) id (mch L O z) := by
  unfold mch; rw [dite_eq_left h]; exact h.choose_spec

theorem measurable_mch (hU : S43.BoundedDisk U) (hO : Measurable O) (hOU : ∀ z, O z ≤ U) :
    Measurable (mch L O) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  have hu := bdd_adm hU
  have e : (fun z => mch L O z φ) = (good L O).indicator fun z => ∫ T, T φ ∂L z := funext fun z => by
    by_cases hz : z ∈ good L O
    · rw [indicator_of_mem hz, gau_mean hu (hOU z) (mch_gau (exists_gau hu hOU hz))]
    · rw [indicator_of_notMem hz]
      have hn : ¬ ∃ M : Fld U, Gau (O z) (L z) id M := fun ⟨M, hM⟩ => hz (good_of_gau hu hOU hM)
      unfold mch; rw [dite_eq_right hn]; rfl
  rw [e]
  exact (measurable_mean φ).indicator (measurableSet_good hU hO hOU)

theorem gau_unique (hU : ZBAdmissible U) {A : Window} (hA : A ≤ U) {ν : Measure (Fld U)}
    [IsProbabilityMeasure ν] {M M' : Fld U} (h : Gau A ν id M) (h' : Gau A ν id M') : M = M' :=
  N25_2.fld_ext fun φ => by rw [← gau_mean hU hA h, gau_mean hU hA h']

end Choice
end CriticalFK.P1136
