import CriticalFK.P1155Free

/-! P1235: a blind event of the field is an exterior event, for every window for which
Laplacians inside and tests off the window are dense. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N37_4Fin (lapT)
open scoped ENNReal NNReal
namespace CriticalFK.P1235
open P201 (gv)
open P1155

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {U : Window} {X : Test U → Ω → ℝ}
  [IsProbabilityMeasure P] (hX : Free P U X)
include hX

/-- **Determination** from the density alone (the proof is the one of `P1155.Free.determined`). -/
theorem determined (hU : Bornology.IsBounded (points U)) {F : Window} (hF : F ≤ U)
    (hdense : ∀ (φ : Test U) {ε : ℝ}, 0 < ε → ∃ u a : Test U, tsupport u ⊆ (F : Set ℂ) ∧
      tsupport a ⊆ (F : Set ℂ)ᶜ ∧ gv (points U) (φ - (lapT U u + a)) ≤ ε) {C : Set Ω}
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
    have iC := (Free.zero_int (P := P) (C := C) mL e).resolve_right (not_not.2 hCm)
    have iu := (Free.zero_int (P := P) (C := univ) mL e).resolve_right (not_not.2 MeasurableSet.univ)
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
    obtain ⟨u, a, hu, ha, hd⟩ := hdense φ (show 0 < (ε / 2) ^ 2 by positivity)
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
      exact mul_le_mul h4 (Free.cis_lip _ _) (norm_nonneg _) (by norm_num)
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

end CriticalFK.P1235
