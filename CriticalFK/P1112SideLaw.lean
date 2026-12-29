import CriticalFK.P1075Plan
import CriticalFK.P202OneLayer
import MoT.S11C3B

/-! P1112: the conditional joint law of the two side restrictions of the lift is the product of the two
Gaussian side laws. `P1075.pair_one` is used on the countable core of tests, and extended by continuity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal Classical
namespace CriticalFK.P1112
open S10 P1013 P202 P1075

/-- The countable core of tests, seen in the whole plane. -/
def core (q : Finset (ℕ × ℕ) × (ℕ × ℕ)) : PlaneTest := testIncl (fb q.1) ⊤ (distGen (fb q.1) q.2)

/-- Every test of an open set is a limit of tests of the core which are supported in the set. -/
theorem exists_core {V : Window} (φ : Test V) : ∃ (q : ℕ → Finset (ℕ × ℕ) × (ℕ × ℕ)) (ψ : ℕ → Test V),
    Tendsto ψ atTop (𝓝 φ) ∧ ∀ i, core (q i) = testIncl V ⊤ (ψ i) := by
  obtain ⟨F, hF, hFV⟩ := exists_fb φ.hasCompactSupport.isCompact V.isOpen φ.tsupport_subset
  have hle : fb F ≤ V := (fb_sub_kb F).trans hFV
  let φ' : Test (fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hF⟩
  obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
  refine ⟨fun i => (F, j i), fun i => testIncl (fb F) V (distGen (fb F) (j i)), ?_, fun i => ?_⟩
  · have h3 := ((testIncl (fb F) V).continuous.tendsto φ').comp hj
    have e : testIncl (fb F) V φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl hle]; rfl
    rwa [e] at h3
  · refine TestFunction.ext fun z => ?_
    unfold core
    rw [coe_testIncl le_top, coe_testIncl le_top, coe_testIncl hle]

theorem charGaussian_add (a b v w : ℝ) : charGaussian (a + b) (v + w) = charGaussian a v * charGaussian b w := by
  unfold charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- A law on plane fields with the product characters on the core has the product side laws. -/
theorem prod_of_core {U V : Window} (hU : ZBAdmissible U) (hV : ZBAdmissible V) (a b : ℝ)
    {μ : Measure PlaneField} [IsProbabilityMeasure μ]
    (h : ∀ q r, tsupport (core q : ℂ → ℝ) ⊆ points U → tsupport (core r : ℂ → ℝ) ⊆ points V →
      ∫ h, cis (h (core q) + h (core r)) ∂μ = charGaussian (a * mass (core q) + b * mass (core r))
        (greenCov (points U) (core q) (core q) + greenCov (points V) (core r) (core r))) :
    μ.map (fun h => (restrictField U h, restrictField V h)) =
      (gffLaw U fun _ => a).prod (gffLaw V fun _ => b) := by
  have := isProbability_gff hU a
  have := isProbability_gff hV b
  have hm : Measurable fun h : PlaneField => (restrictField U h, restrictField V h) :=
    (Lib.N2_3R.measurable_restrictField le_top).prodMk (Lib.N2_3R.measurable_restrictField le_top)
  have : IsProbabilityMeasure (μ.map fun h : PlaneField => (restrictField U h, restrictField V h)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine MoT.S11C3.pair_law_ext fun φ ψ => ?_
  have hR : ∫ p, cis (p.1 φ) * cis (p.2 ψ) ∂(gffLaw U fun _ => a).prod (gffLaw V fun _ => b) =
      charGaussian (a * ∫ z, φ z) (greenCov (points U) φ φ) *
        charGaussian (b * ∫ z, ψ z) (greenCov (points V) ψ ψ) := by
    rw [integral_prod_mul (fun h : Fld U => cis (h φ)) (fun h : Fld V => cis (h ψ)),
      gff_char_const hU, gff_char_const hV]
  have hφ : ∀ h : PlaneField, restrictField U h φ = h (testIncl U ⊤ φ) := fun h => by
    rw [Lib.N25_2.restrictField_eq le_top]; rfl
  have hψ : ∀ h : PlaneField, restrictField V h ψ = h (testIncl V ⊤ ψ) := fun h => by
    rw [Lib.N25_2.restrictField_eq le_top]; rfl
  have hc : Measurable fun p : Fld U × Fld V => cis (p.1 φ) * cis (p.2 ψ) :=
    ((MoT.S11C3.meas_cis φ).comp measurable_fst).mul ((MoT.S11C3.meas_cis ψ).comp measurable_snd)
  rw [hR, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [hφ, hψ, ← P201.cis_add]
  obtain ⟨q, f, hf, hq⟩ := exists_core φ
  obtain ⟨r, g, hg, hr⟩ := exists_core ψ
  have hcU : ∀ i, (core (q i) : ℂ → ℝ) = f i := fun i => by rw [hq, coe_testIncl le_top]
  have hcV : ∀ i, (core (r i) : ℂ → ℝ) = g i := fun i => by rw [hr, coe_testIncl le_top]
  have h1 : ∀ i, ∫ h, cis (h (testIncl U ⊤ (f i)) + h (testIncl V ⊤ (g i))) ∂μ =
      charGaussian (a * ∫ z, f i z) (greenCov (points U) (f i) (f i)) *
        charGaussian (b * ∫ z, g i z) (greenCov (points V) (g i) (g i)) := fun i => by
    have h2 := h (q i) (r i) (by rw [hcU]; exact (f i).tsupport_subset) (by rw [hcV]; exact (g i).tsupport_subset)
    rw [← hq, ← hr, h2, charGaussian_add]
    unfold mass
    rw [hcU, hcV]
  have hcc : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  have hlim : ∀ {W : Window} (_ : ZBAdmissible W) (c : ℝ) {u : ℕ → Test W} {v : Test W}, Tendsto u atTop (𝓝 v) →
      Tendsto (fun i => charGaussian (c * ∫ z, u i z) (greenCov (points W) (u i) (u i))) atTop
        (𝓝 (charGaussian (c * ∫ z, v z) (greenCov (points W) v v))) := by
    intro W hW c u v hu
    have h5 := Lib.N27_1Fin.tendsto_cov (A := W) hW le_rfl hu
    have h6 : Tendsto (fun i => c * ∫ z, u i z) atTop (𝓝 (c * ∫ z, v z)) := by
      simp only [← integral_const_mul, ← Lib.N25_2.regular_apply (locInt_const c (points W))]
      exact ((regular W fun _ => c).continuous.tendsto v).comp hu
    exact (hcc.tendsto _).comp (h6.prodMk_nhds h5)
  have h8 : Tendsto (fun i => ∫ h, cis (h (testIncl U ⊤ (f i)) + h (testIncl V ⊤ (g i))) ∂μ) atTop
      (𝓝 (∫ h, cis (h (testIncl U ⊤ φ) + h (testIncl V ⊤ ψ)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun h => (Lib.N27_1Fin.norm_cis_one _).le) (ae_of_all _ fun T => ?_)
    · exact (Lib.N27_1Fin.cis_cont.measurable.comp
        ((measurable_distOn_apply _).add (measurable_distOn_apply _))).aestronglyMeasurable
    · exact (Lib.N27_1Fin.cis_cont.tendsto _).comp
        (((T.continuous.tendsto _).comp (((testIncl U ⊤).continuous.tendsto φ).comp hf)).add
          ((T.continuous.tendsto _).comp (((testIncl V ⊤).continuous.tendsto ψ).comp hg)))
  exact tendsto_nhds_unique h8 (((hlim hU a hf).mul (hlim hV b hg)).congr fun i => (h1 i).symm)

/-- **The two sides of a marked wall carry independent Gaussian fields, given the wall.** -/
theorem Gap1_of : CriticalFK.P1075.Gap1 := by
  intro p Q hQ L hm he B hB hfin
  have := joint_finite (L := L) hfin
  refine ⟨fieldKernel Q L B, inferInstance, ?_, ?_⟩
  · rw [← joint_fst hm]
    exact kernel_joint Q L B
  rw [← joint_fst hm]
  have h1 : ∀ᵐ W ∂(joint Q L B).fst, ∀ q r,
      tsupport (core q : ℂ → ℝ) ⊆ points (sw .left W) → tsupport (core r : ℂ → ℝ) ⊆ points (sw .right W) →
      ∫ h, cis (h (core q) + h (core r)) ∂fieldKernel Q L B W =
        charGaussian (W.datum .left * mass (core q) + W.datum .right * mass (core r))
          (greenCov (points (sw .left W)) (core q) (core q) + greenCov (points (sw .right W)) (core r) (core r)) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun r => pair_one hQ hm he hB hfin _ _
  filter_upwards [h1, ae_fst_valid hQ hm B] with W h2 hW
  simp only [sw_eq hW] at h2
  exact ⟨hW, prod_of_core (P209.sideWindow_adm hW .left) (P209.sideWindow_adm hW .right) _ _ h2⟩

#print axioms Gap1_of
end CriticalFK.P1112
