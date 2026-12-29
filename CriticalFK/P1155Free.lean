import CriticalFK.P1155Char
import CriticalFK.P1155Dense

/-! P1155: a centred Gaussian family over the tests of a bounded window, and events
which do not see the field in an open set `F`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N37_4Fin (lapT)
open scoped ENNReal NNReal
namespace CriticalFK.P1155
open P201 (gv)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window} {X : Test U → Ω → ℝ}

/-- A centred Gaussian field with the Green variances of `U`, read on tests. -/
structure Free (P : Measure Ω) (U : Window) (X : Test U → Ω → ℝ) : Prop where
  meas : ∀ φ, Measurable (X φ)
  add : ∀ φ ψ ω, X (φ + ψ) ω = X φ ω + X ψ ω
  smul : ∀ (c : ℝ) φ ω, X (c • φ) ω = c * X φ ω
  char : ∀ φ, ∫ ω, cis (X φ ω) ∂P = charGaussian 0 (gv (points U) φ)

/-- The tests supported off `F`. -/
def ext (X : Test U → Ω → ℝ) (F : Set ℂ) : MeasurableSpace Ω :=
  ⨆ a : inS U Fᶜ, MeasurableSpace.comap (X a) inferInstance

/-- The energy of a Laplacian. -/
def ener (u : Test U) : ℝ := gv (points U) (lapT U u)

/-- The event `C` does not see the field in `F`. -/
def Blind (P : Measure Ω) (X : Test U → Ω → ℝ) (F : Set ℂ) (C : Set Ω) : Prop :=
  ∀ u a : Test U, tsupport u ⊆ F → tsupport a ⊆ Fᶜ →
    ∫ ω in C, cis (X (a + lapT U u) ω) ∂P = charGaussian 0 (ener u) * ∫ ω in C, cis (X a ω) ∂P

theorem charG_zero_add (v w : ℝ) : charGaussian 0 (v + w) = charGaussian 0 v * charGaussian 0 w := by
  unfold charGaussian; rw [← Complex.exp_add]; push_cast; ring_nf

namespace Free
variable [IsProbabilityMeasure P] (hX : Free P U X)
include hX

omit [IsProbabilityMeasure P] in
theorem sum (s : Finset (Test U)) (t : Test U → ℝ) (ω : Ω) :
    X (∑ i ∈ s, t i • i) ω = ∑ i ∈ s, t i * X i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := hX.smul 0 0 ω
    rw [zero_smul, zero_mul] at this
    simpa using this
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hX.add, hX.smul, ih]

omit [IsProbabilityMeasure P] in
theorem sub (φ ψ : Test U) (ω : Ω) : X (φ - ψ) ω = X φ ω - X ψ ω := by
  rw [show φ - ψ = φ + (-1 : ℝ) • ψ by rw [neg_one_smul, sub_eq_add_neg], hX.add, hX.smul]; ring

omit [IsProbabilityMeasure P] in
theorem ext_le (F : Set ℂ) : ext X F ≤ mΩ := iSup_le fun a => (hX.meas a).comap_le

omit [IsProbabilityMeasure P] in
theorem ext_meas {F : Set ℂ} {a : Test U} (ha : tsupport a ⊆ Fᶜ) : Measurable[ext X F] (X a) :=
  (comap_measurable (X a)).mono (le_iSup (fun a : inS U Fᶜ => MeasurableSpace.comap (X a) inferInstance)
    ⟨a, ha⟩) le_rfl

omit [IsProbabilityMeasure P] in
theorem ext_mono {F F' : Set ℂ} (h : F ⊆ F') : ext X F' ≤ ext X F :=
  iSup_le fun a => (hX.ext_meas (F := F) (a.2.trans (compl_subset_compl.2 h))).comap_le

omit [IsProbabilityMeasure P] in
/-- Characters of all tests off `F` determine integrals over exterior events. -/
theorem kill_ext {F : Set ℂ} {Z : Ω → ℂ} (hZ : Integrable Z P)
    (h : ∀ a : Test U, tsupport a ⊆ Fᶜ → ∫ ω, Z ω * cis (X a ω) ∂P = 0) {B : Set Ω}
    (hB : MeasurableSet[ext X F] B) : ∫ ω in B, Z ω ∂P = 0 := by
  classical
  refine kill (Y := fun a : inS U Fᶜ => X a) (fun a => hX.meas a) (fun s t => ?_) hZ
    (fun a => h a a.2) hB
  refine ⟨∑ i ∈ s, t i • i, fun ω => ?_⟩
  have h1 := hX.sum (Finset.image Subtype.val s) (fun φ => if hφ : φ ∈ inS U Fᶜ then t ⟨φ, hφ⟩ else 0) ω
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),
    Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)] at h1
  simpa using h1

/-- The law of one test. -/
theorem law (hU : Bornology.IsBounded (points U)) (φ : Test U) :
    P.map (X φ) = gaussianReal 0 (gv (points U) φ).toNNReal := by
  have hv : 0 ≤ gv (points U) φ := P201.gv_nonneg hU le_rfl φ
  have := (Measure.isProbabilityMeasure_map_iff (hX.meas φ).aemeasurable).2 ‹IsProbabilityMeasure P›
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_gaussianReal, charFun_apply_real, integral_map (hX.meas φ).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have h1 := hX.char (t • φ)
  rw [P201.gv_smul] at h1
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h1.trans ?_)
  · show Complex.exp (t * X φ ω * Complex.I) = cis (X (t • φ) ω)
    rw [hX.smul]; unfold cis; push_cast; ring_nf
  · unfold charGaussian
    rw [Real.coe_toNNReal _ hv]; push_cast; ring_nf

theorem int_abs (hU : Bornology.IsBounded (points U)) (φ : Test U) :
    Integrable (X φ) P ∧ ∫ ω, |X φ ω| ∂P ≤ Real.sqrt (gv (points U) φ) := by
  have hv : 0 ≤ gv (points U) φ := P201.gv_nonneg hU le_rfl φ
  have h1 : MemLp (id : ℝ → ℝ) 2 (P.map (X φ)) := by rw [hX.law hU]; exact memLp_id_gaussianReal 2
  have h2 : MemLp (X φ) 2 P := (memLp_map_measure_iff aestronglyMeasurable_id (hX.meas φ).aemeasurable).1 h1
  have h3 : ∫ ω, X φ ω ^ 2 ∂P = gv (points U) φ := by
    have h4 : ∫ x, x ^ 2 ∂(P.map (X φ)) = ∫ ω, X φ ω ^ 2 ∂P :=
      integral_map (hX.meas φ).aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))
    rw [← h4, hX.law hU]
    have h5 := variance_id_gaussianReal (μ := 0) (v := (gv (points U) φ).toNNReal)
    rw [variance_eq_integral aemeasurable_id] at h5
    simp only [id, integral_id_gaussianReal, sub_zero] at h5
    rw [h5, Real.coe_toNNReal _ hv]
  refine ⟨h2.integrable (by norm_num), Real.le_sqrt_of_sq_le ?_⟩
  have h5 : 0 ≤ Var[|X φ|; P] := variance_nonneg _ _
  rw [variance_eq_sub h2.abs] at h5
  have h6 : ∫ ω, (|X φ| ^ 2) ω ∂P = gv (points U) φ := by
    rw [← h3]; exact integral_congr_ae (ae_of_all _ fun ω => sq_abs _)
  rw [h6] at h5
  exact sub_nonneg.1 h5

omit hX [IsProbabilityMeasure P] in
theorem cis_lip (x y : ℝ) : ‖cis x - cis y‖ ≤ |x - y| := by
  have h1 : cis x - cis y = cis y * (cis (x - y) - 1) := by
    rw [mul_sub, ← cis_add, mul_one]; ring_nf
  rw [h1, norm_mul, cis_norm, one_mul]
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rw [mul_comm] at this
  exact this

/-- Characters are continuous in the variance. -/
theorem char_close (hU : Bornology.IsBounded (points U)) (φ ψ : Test U) (B : Set Ω) :
    ‖(∫ ω in B, cis (X φ ω) ∂P) - ∫ ω in B, cis (X ψ ω) ∂P‖ ≤ Real.sqrt (gv (points U) (φ - ψ)) := by
  rw [← integral_sub (cis_int (hX.meas φ)).integrableOn (cis_int (hX.meas ψ)).integrableOn]
  obtain ⟨i1, h1⟩ := hX.int_abs hU (φ - ψ)
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ h1)
  refine le_trans ?_ (setIntegral_le_integral (s := B) i1.abs (ae_of_all _ fun _ => abs_nonneg _))
  refine integral_mono ((cis_int (hX.meas φ)).sub (cis_int (hX.meas ψ))).norm.integrableOn
    i1.abs.integrableOn fun ω => ?_
  show ‖cis (X φ ω) - cis (X ψ ω)‖ ≤ |X (φ - ψ) ω|
  rw [hX.sub]; exact cis_lip _ _

omit [IsProbabilityMeasure P] in
theorem cis_add_test (φ ψ : Test U) (ω : Ω) : cis (X (φ + ψ) ω) = cis (X φ ω) * cis (X ψ ω) := by
  rw [hX.add, cis_add]

/-- The whole space is blind. -/
theorem blind_univ (hU : Bornology.IsBounded (points U)) {F : Window} (hF : F ≤ U) :
    Blind P X (F : Set ℂ) univ := by
  intro u a hu ha
  have h1 := gv_lap hU le_rfl a u u.tsupport_subset
  have h2 : ∫ z, u z * a z = 0 := by
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans (integral_zero _ _)
    show u z * a z = 0
    by_cases hz : z ∈ tsupport u
    · rw [image_eq_zero_of_notMem_tsupport fun h => ha h (hu hz), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have h1' : gv (points U) (a + lapT U u) = gv (points U) a + 2 * (∫ z, u z * a z) + ener u := h1
  rw [setIntegral_univ, setIntegral_univ, hX.char, hX.char, h1', h2, mul_zero, add_zero, charG_zero_add]
  ring

omit hX [IsProbabilityMeasure P] in
theorem zero_int [IsFiniteMeasure P] {C : Set Ω} {Y : Ω → ℝ} (hY : Measurable Y) (c : ℂ) :
    Integrable (fun ω => C.indicator (fun _ => (1 : ℂ)) ω * (cis (Y ω) - c)) P ∨ ¬ MeasurableSet C := by
  by_cases hC : MeasurableSet C
  · left
    have h1 : Integrable (fun ω => cis (Y ω) - c) P := (cis_int hY).sub (integrable_const c)
    refine (h1.indicator hC).congr (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ C <;> simp [hω]
  · exact Or.inr hC

/-- A blind event stays blind after intersection with exterior events. -/
theorem blind_ext {F : Set ℂ} {C : Set Ω} (hC : MeasurableSet C) (h : Blind P X F C)
    {u : Test U} (hu : tsupport u ⊆ F) {B : Set Ω} (hB : MeasurableSet[ext X F] B) :
    ∫ ω in B, C.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - charGaussian 0 (ener u)) ∂P = 0 := by
  have hi := (zero_int (P := P) (C := C) (hX.meas (lapT U u)) (charGaussian 0 (ener u))).resolve_right
    (not_not.2 hC)
  refine hX.kill_ext hi (fun a ha => ?_) hB
  have h1 := h u a hu ha
  have i1 := (cis_int (P := P) (hX.meas (a + lapT U u))).integrableOn (s := C)
  have i2 := ((cis_int (P := P) (hX.meas a)).const_mul (charGaussian 0 (ener u))).integrableOn (s := C)
  rw [← integral_const_mul, ← sub_eq_zero, ← integral_sub i1 i2, ← integral_indicator hC] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ C
  · simp only [indicator_of_mem hω, one_mul, hX.cis_add_test]; ring
  · simp [indicator_of_notMem hω]

/-- **Determination.** A blind event of the field is an exterior event, up to a null set. -/
theorem determined (hU : Bornology.IsBounded (points U)) {F : Window} (hF : F ≤ U) (N : Finset ℂ)
    (hN : ∀ z ∈ closure (F : Set ℂ), z ∉ N → Good F z) {C : Set Ω}
    (hC : MeasurableSet[ext X ∅] C) (h : Blind P X (F : Set ℂ) C) :
    ∃ C', MeasurableSet[ext X (F : Set ℂ)] C' ∧ C =ᵐ[P] C' := by
  have hCm : MeasurableSet C := hX.ext_le _ C hC
  have hle : ext X (F : Set ℂ) ≤ mΩ := hX.ext_le _
  have hle' : ext X (F : Set ℂ) ≤ ext X ∅ := hX.ext_mono (empty_subset _)
  let f : Ω → ℝ := C.indicator fun _ => 1
  have hf : Integrable f P := (integrable_const 1).indicator hCm
  set g : Ω → ℝ := P[f | ext X (F : Set ℂ)] with hg
  have hgm : StronglyMeasurable[ext X (F : Set ℂ)] g := stronglyMeasurable_condExp
  have hgi : Integrable g P := integrable_condExp
  have hgb : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 := by
    have := ae_bdd_abs_condExp_of_ae_bdd_abs (m := ext X (F : Set ℂ)) (μ := P) (R := 1) (f := f) (ae_of_all _ fun ω => by
      by_cases hω : ω ∈ C <;> simp [f, hω])
    filter_upwards [this] with ω h1 using h1
  let W : Ω → ℂ := fun ω => ((f ω - g ω : ℝ) : ℂ)
  have hWi : Integrable W P := (hf.sub hgi).ofReal
  have hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ 2 := by
    filter_upwards [hgb] with ω h1
    have h2 : ‖f ω‖ ≤ 1 := by by_cases hω : ω ∈ C <;> simp [f, hω]
    show ‖((f ω - g ω : ℝ) : ℂ)‖ ≤ 2
    rw [Complex.norm_real]
    exact (norm_sub_le _ _).trans (by linarith)
  -- exterior integrals of W vanish
  have hW0 : ∀ B, MeasurableSet[ext X (F : Set ℂ)] B → ∫ ω in B, W ω ∂P = 0 := fun B hB => by
    show ∫ ω in B, ((f ω - g ω : ℝ) : ℂ) ∂P = 0
    refine (integral_ofReal (𝕜 := ℂ) (f := fun ω => f ω - g ω)).trans ?_
    rw [integral_sub hf.integrableOn hgi.integrableOn, setIntegral_condExp hle hf hB,
      sub_self]; simp
  -- tests of the dense family
  have key : ∀ u a : Test U, tsupport u ⊆ (F : Set ℂ) → tsupport a ⊆ (F : Set ℂ)ᶜ →
      ∫ ω, W ω * cis (X (lapT U u + a) ω) ∂P = 0 := by
    intro u a hu ha
    set e := charGaussian 0 (ener u) with he
    have ma : StronglyMeasurable[ext X (F : Set ℂ)] fun ω => cis (X a ω) :=
      (cis_meas.comp (hX.ext_meas ha)).stronglyMeasurable
    have mL := hX.meas (lapT U u)
    have iC := (zero_int (P := P) (C := C) mL e).resolve_right (not_not.2 hCm)
    have iu := (zero_int (P := P) (C := univ) mL e).resolve_right (not_not.2 MeasurableSet.univ)
    have t1 : ∫ ω, cis (X a ω) * (C.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e)) ∂P = 0 :=
      pull hle iC (fun B hB => hX.blind_ext hCm h hu hB) ma fun ω => (cis_norm _).le
    -- the truncated version of the conditional expectation
    let g' : Ω → ℝ := fun ω => max (-1) (min 1 (g ω))
    have hg' : g' =ᵐ[P] g := by
      filter_upwards [hgb] with ω h1
      rw [Real.norm_eq_abs, abs_le] at h1
      show max (-1) (min 1 (g ω)) = g ω
      rw [min_eq_right h1.2, max_eq_right h1.1]
    have hg'b : ∀ ω, ‖g' ω‖ ≤ 1 := fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hg'm : StronglyMeasurable[ext X (F : Set ℂ)] g' :=
      (measurable_const.max (measurable_const.min hgm.measurable)).stronglyMeasurable
    have t2 : ∫ ω, (cis (X a ω) * (g' ω : ℂ)) *
        (univ.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e)) ∂P = 0 :=
      pull hle iu (fun B hB => hX.blind_ext MeasurableSet.univ (hX.blind_univ hU hF) hu hB)
        (ma.mul (Complex.continuous_ofReal.comp_stronglyMeasurable hg'm)) fun ω => by
          rw [norm_mul, cis_norm, one_mul, Complex.norm_real]; exact hg'b ω
    have t3 : ∫ ω, cis (X a ω) * W ω ∂P = 0 := pull hle hWi hW0 ma fun ω => (cis_norm _).le
    have j1 : Integrable (fun ω => cis (X a ω) *
        (C.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e))) P :=
      iC.bdd_mul (c := 1) (ma.mono hle).aestronglyMeasurable (ae_of_all _ fun ω => (cis_norm _).le)
    have j2 : Integrable (fun ω => (cis (X a ω) * (g' ω : ℂ)) *
        (univ.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e))) P :=
      iu.bdd_mul (c := 1) ((ma.mul (Complex.continuous_ofReal.comp_stronglyMeasurable hg'm)).mono
        hle).aestronglyMeasurable (ae_of_all _ fun ω => by
          rw [norm_mul, cis_norm, one_mul, Complex.norm_real]; exact hg'b ω)
    have j3 : Integrable (fun ω => cis (X a ω) * W ω) P :=
      hWi.bdd_mul (c := 1) (ma.mono hle).aestronglyMeasurable (ae_of_all _ fun ω => (cis_norm _).le)
    have hsum : ∫ ω, W ω * cis (X (lapT U u + a) ω) ∂P =
        ((∫ ω, cis (X a ω) * (C.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e)) ∂P) -
          ∫ ω, (cis (X a ω) * (g' ω : ℂ)) *
            (univ.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e)) ∂P) +
          e * ∫ ω, cis (X a ω) * W ω ∂P := by
      have j12 : Integrable (fun ω => cis (X a ω) *
          (C.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e)) - (cis (X a ω) * (g' ω : ℂ)) *
            (univ.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e))) P := j1.sub j2
      rw [← integral_const_mul, ← integral_sub j1 j2, ← integral_add j12 (j3.const_mul e)]
      refine integral_congr_ae ?_
      filter_upwards [hg'] with ω h1
      have h2 : ((f ω : ℝ) : ℂ) = C.indicator (fun _ => (1 : ℂ)) ω := by
        by_cases hω : ω ∈ C <;> simp [f, hω]
      show ((f ω - g ω : ℝ) : ℂ) * cis (X (lapT U u + a) ω) =
        cis (X a ω) * (C.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e)) -
          cis (X a ω) * (g' ω : ℂ) * (univ.indicator (fun _ => (1 : ℂ)) ω * (cis (X (lapT U u) ω) - e)) +
          e * (cis (X a ω) * ((f ω - g ω : ℝ) : ℂ))
      rw [hX.cis_add_test, h1, ← h2, indicator_univ]; push_cast; ring
    rw [hsum, t1, t2, t3]; simp
  -- all tests
  have all : ∀ φ : Test U, ∫ ω, W ω * cis (X φ ω) ∂P = 0 := by
    intro φ
    refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
    obtain ⟨u, a, hu, ha, hd⟩ := dense hU hF N hN φ (show 0 < (ε / 2) ^ 2 by positivity)
    obtain ⟨i1, h1⟩ := hX.int_abs hU (φ - (lapT U u + a))
    have h2 : ∫ ω, |X (φ - (lapT U u + a)) ω| ∂P ≤ ε / 2 :=
      h1.trans (Real.sqrt_le_iff.2 ⟨by positivity, hd⟩)
    have k1 := mul_cis_int hWi (hX.meas φ)
    have k2 := mul_cis_int hWi (hX.meas (lapT U u + a))
    have h3 : ∫ ω, W ω * cis (X φ ω) ∂P =
        ∫ ω, (W ω * cis (X φ ω) - W ω * cis (X (lapT U u + a) ω)) ∂P := by
      rw [integral_sub k1 k2, key u a hu ha, sub_zero]
    rw [h3, zero_add]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (k1.sub k2).norm (i1.abs.const_mul 2) ?_).trans ?_)
    · filter_upwards [hWb] with ω h4
      show ‖W ω * cis (X φ ω) - W ω * cis (X (lapT U u + a) ω)‖ ≤ 2 * |X (φ - (lapT U u + a)) ω|
      rw [← mul_sub, norm_mul, hX.sub]
      exact mul_le_mul h4 (cis_lip _ _) (norm_nonneg _) (by norm_num)
    · rw [integral_const_mul]; linarith
  have hfg : f =ᵐ[P] g := by
    have hm0 : StronglyMeasurable[ext X ∅] fun ω => f ω - g ω :=
      (stronglyMeasurable_const.indicator hC).sub (hgm.mono hle')
    have h1 : (fun ω => f ω - g ω) =ᵐ[P.trim (hX.ext_le ∅)] 0 := by
      refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs _ => ?_) (fun s hs _ => ?_)
      · exact ((hf.sub hgi).trim (hX.ext_le ∅) hm0).integrableOn
      · rw [← setIntegral_trim (hX.ext_le ∅) hm0 hs]
        have h2 := hX.kill_ext (F := ∅) hWi (fun a _ => all a) hs
        have h3 : ∫ ω in s, W ω ∂P = ((∫ ω in s, (f ω - g ω) ∂P : ℝ) : ℂ) := integral_ofReal
        rw [h3] at h2; exact_mod_cast h2
    filter_upwards [ae_eq_of_ae_eq_trim h1] with ω h2
    exact sub_eq_zero.1 h2
  refine ⟨{ω | g ω = 1}, hgm.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [hfg] with ω h1
  refine propext ?_
  show ω ∈ C ↔ g ω = 1
  rw [← h1]
  by_cases hω : ω ∈ C <;> simp [f, hω]

end Free
end CriticalFK.P1155
