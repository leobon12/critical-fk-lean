import CriticalFK.P1069Glue
import CriticalFK.P1069Anchor
import CriticalFK.P1069Kernel
import CriticalFK.P204SideCharacter
import CriticalFK.P204LoopRegularity

/-! P1069: the counted loops inside a compact set, given the field, have an intensity which is a function of the
field near the set. Only the free field given a marked loop is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl restrictDist restrictDist_apply IsZBGFFExtOn measurable_restrictDist)
open scoped ENNReal
namespace CriticalFK.P1069
open S10 P202

theorem shift_wallShift (W : Wall) (x y c : ℝ) (T : PlaneField) :
    shift (T + wallShift W x y) c = T + wallShift W (x + c) (y + c) := by
  classical
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [Lib.N21_2.shift_apply]
  show T φ + wallShift W x y φ + c * mass φ = T φ + wallShift W (x + c) (y + c) φ
  rw [wallShift_apply, wallShift_apply, add_assoc]
  congr 1
  unfold mass
  have hφi : Integrable (φ : ℂ → ℝ) := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hi : Integrable fun z => wallMean W x y z * φ z := by
    refine (hφi.norm.const_mul (|x| + |y|)).mono'
      ((measurable_wallMean W x y).mul φ.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (abs_wallMean W x y z) (norm_nonneg _)
  rw [← integral_const_mul, ← integral_add hi (hφi.const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show wallMean W x y z * φ z + c * φ z = wallMean W (x + c) (y + c) z * φ z
  unfold wallMean
  split_ifs <;> ring

/-- The marked field has the original marginal, up to its density. -/
theorem cam_field_ac (hb : U6_1b) (p : Bool) : (cam p).map (fun x => x.1.1) ≪ auxiliaryLaw := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  have hm : Measurable fun x : PalmSample => x.1.1 := measurable_fst.comp measurable_fst
  rw [Measure.map_apply hm hS]
  have h1 : ∀ᵐ J ∂auxiliaryLaw, J ∉ S := measure_eq_zero_iff_ae_notMem.1 h0
  rw [← (hb p).1.2.1] at h1
  have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
  exact measure_eq_zero_iff_ae_notMem.2 ((P208.ae_wallCampbell_iff _ fun x => x.1.1 ∉ S).2 (h2.mono fun x hx _ _ => hx))

section one
variable (hb : U6_1b) (p : Bool) {E : Set Wall} (hE : MeasurableSet E) (hfin : cam p (Prod.snd ⁻¹' E) < ∞)
  [IsFiniteMeasure (jl p E)]
include hb hE hfin

/-- The field of a marked loop, given the loop, is the moved zero field off the loop. -/
theorem fibre_ambient {K : Set ℂ} (hEK : ∀ W ∈ E, W.loop.trace ⊆ pt '' K) :
    ∀ᵐ W ∂(jl p E).fst, W.Valid ∧ W.loop.trace ⊆ pt '' K ∧ ∃ ν : Measure PlaneField, IsProbabilityMeasure ν ∧
      IsZBGFFExtOn (offWall W) ⊤ id ν ∧ lk p E W = ν.map fun T => T + wallShift W (W.datum .left) (W.datum .right) := by
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PalmSample := ⟨((Quot.mk _ 0, fun _ => none), defaultWall)⟩
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hf := (aem_pair hb p).restrict (s := Prod.snd ⁻¹' E)
  have h1 : ∀ᵐ y ∂jl p E, y.1 ∈ E ∧ NegativeRegularity y.2 ∧ SmallCarpet ⊤ (pt ⁻¹' y.1.loop.trace) := by
    unfold jl
    rw [Measure.map_congr hf.ae_eq_mk]
    refine P202.ae_map_of hf.measurable_mk ?_
    filter_upwards [hf.ae_eq_mk, ae_restrict_of_ae (P204.loopRegularity_of hb p), ae_restrict_mem (measurable_snd hE)]
      with x hx h2 h3
    rw [← hx]
    exact ⟨h3, h2⟩
  rw [← lk_joint p E] at h1
  have h2 := Measure.ae_ae_of_ae_compProd h1
  have h3 : ∀ᵐ W ∂(jl p E).fst, ∀ q r,
      tsupport (P1112.core q : ℂ → ℝ) ⊆ points (sw .left W) → tsupport (P1112.core r : ℂ → ℝ) ⊆ points (sw .right W) →
      ∫ h, cis (h (P1112.core q) + h (P1112.core r)) ∂lk p E W =
        charGaussian (W.datum .left * mass (P1112.core q) + W.datum .right * mass (P1112.core r))
          (greenCov (points (sw .left W)) (P1112.core q) (P1112.core q) +
            greenCov (points (sw .right W)) (P1112.core r) (P1112.core r)) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun r => P204.side_pair_character hb p hE hfin _ _
  filter_upwards [h2, h3, ae_fst_valid hb p E] with W h4 h5 hW
  obtain ⟨T, hT⟩ := h4.exists
  have hWK := hEK W hT.1
  simp only [sw_eq hW] at h5
  exact ⟨hW, hWK, wall_ambient hW (pole_off hWK) hT.2.2 (h4.mono fun _ h => h.2.1) _ _
    (P1112.prod_of_core (P209.sideWindow_adm hW .left) (P209.sideWindow_adm hW .right) _ _ h5)⟩

/-- **The intensity of the loops in `K` is a function of the field near `K`.** -/
theorem loop_intensity_local {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d)
    (hEK : ∀ W ∈ E, W.loop.trace ⊆ pt '' K) :
    ∃ (φ : PlaneTest) (hφ : mass φ = 1), tsupport (φ : ℂ → ℝ) ⊆ points (near K d) ∧
      ∃ N : Kernel (Fld (near K d)) Wall, IsSFiniteKernel N ∧
        ((cam p).restrict (Prod.snd ⁻¹' E)).map
            (fun x => (Lib.N21_2.anchorLift commonPeriod_pos hφ x.1.1, x.2)) =
          (auxiliaryLaw.map (Lib.N21_2.anchorLift commonPeriod_pos hφ)) ⊗ₘ
            (N.comap (restrictDist (near K d)) (measurable_restrictDist _)) := by
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  obtain ⟨Ω, _, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  obtain ⟨κ, hκ, hκ0, hκW⟩ := exists_glue hh hK hKne hd
  obtain ⟨ψ, hψ⟩ := Lib.N30_2BoundaryHilbertSchmidt.exists_unit_anchor (U := near K d)
    (hKne.mono (self_subset_thickening hd K))
  let φ : PlaneTest := testIncl (near K d) ⊤ ψ
  have hφ : mass φ = 1 := by
    show ∫ z, testIncl (near K d) ⊤ ψ z = 1
    rw [coe_testIncl le_top]; exact hψ
  have hφs : tsupport (φ : ℂ → ℝ) ⊆ points (near K d) := by
    show tsupport (testIncl (near K d) ⊤ ψ : ℂ → ℝ) ⊆ _
    rw [coe_testIncl le_top]; exact ψ.tsupport_subset
  refine ⟨φ, hφ, hφs, ?_⟩
  set r := commonPeriod with hr
  have hr0 : 0 < r := commonPeriod_pos
  set ℓ := Lib.N21_2.anchorLift hr0 hφ with hℓ
  have hℓm : Measurable ℓ := Lib.N21_2.measurable_anchorLift hr0 hφ
  set aF := Lib.N21_2.anchorField r φ with haF
  have haFm : Measurable aF := Lib.N21_2.measurable_anchorField r φ
  have hres := measurable_restrictDist (D := (⊤ : Window)) (near K d)
  have hq : Measurable fun x : PalmSample => (ℓ x.1.1, x.2) :=
    (hℓm.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
  have hfm : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have : IsFiniteMeasure (auxiliaryLaw.map ℓ) := inferInstance
  refine local_intensity (hres) κ ?_ ?_ ?_
  · exact anchored_base hr0 hφ hφs hh.1 κ hκ0
  · have hm : Measurable fun x : PalmSample => x.1.1 := measurable_fst.comp measurable_fst
    have hm' : Measurable fun x : PlaneField × Wall => restrictDist (near K d) x.1 := hres.comp measurable_fst
    rw [Measure.map_map hm' hq, Measure.map_map hres hℓm]
    have h1 := ((Measure.absolutelyContinuous_of_le
      (Measure.restrict_le_self (μ := cam p) (s := Prod.snd ⁻¹' E))).map hm).trans (cam_field_ac hb p)
    have h2 := h1.map (hres.comp hℓm)
    rwa [Measure.map_map (hres.comp hℓm) hm] at h2
  · intro B C hB hC
    have hg : Measurable fun y : Wall × PlaneField => (aF y.2, y.1) := (haFm.comp measurable_snd).prodMk measurable_fst
    have e1 : ((cam p).restrict (Prod.snd ⁻¹' E)).map (fun x => (ℓ x.1.1, x.2)) =
        (jl p E).map fun y => (aF y.2, y.1) := by
      unfold jl
      rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (aem_pair hb p).restrict]
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_of_ae (hb p).1.2.2.2.2.2.2.1] with x hx
      show (ℓ x.1.1, x.2) = (aF (liftAtWall x.1.1 x.2), x.2)
      have h3 : reduceField r (liftAtWall x.1.1 x.2) = x.1.1 := hx.1
      have h4 : ℓ (reduceField r (liftAtWall x.1.1 x.2)) = aF (liftAtWall x.1.1 x.2) :=
        Lib.N21_2.anchorLift_reduce hr0 hφ _
      rw [← h4, h3]
    have hκm : Measurable fun T : PlaneField => κ (restrictDist (near K d) T) B := (κ.measurable_coe hB).comp hres
    rw [e1, Measure.map_apply hg (hB.prod hC),
      setLIntegral_map (f := fun x : PlaneField × Wall => κ (restrictDist (near K d) x.1) B) (measurable_snd hC)
        (hκm.comp measurable_fst) hg]
    have e2 : (fun y : Wall × PlaneField => (aF y.2, y.1)) ⁻¹' B ×ˢ C = C ×ˢ (aF ⁻¹' B) := by
      ext y; simp only [mem_preimage, mem_prod]; tauto
    have e3 : (fun y : Wall × PlaneField => (aF y.2, y.1)) ⁻¹' (Prod.snd ⁻¹' C) = C ×ˢ univ := by
      ext y; simp
    rw [e2, e3]
    conv_lhs => rw [← lk_joint p E]
    conv_rhs => rw [← lk_joint p E]
    rw [Measure.compProd_apply_prod hC (haFm hB),
      Measure.setLIntegral_compProd (f := fun y : Wall × PlaneField => κ (restrictDist (near K d) (aF y.2)) B)
        ((hκm.comp haFm).comp measurable_snd) hC MeasurableSet.univ]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [fibre_ambient hb p hE hfin hEK] with W hW
    obtain ⟨hWv, hWK, ν, hν1, hν, he⟩ := hW
    have h4 : Given ((lk p E W).map aF) (restrictDist (near K d)) id κ := by
      refine anchored_given hr0 hφ hφs κ fun n => ?_
      rw [he, Measure.map_map (measurable_shift _) (Lib.N25_2.measurable_add_fld _)]
      have e4 : (fun T : PlaneField => shift T (n * r)) ∘ (fun T => T + wallShift W (W.datum .left) (W.datum .right)) =
          fun T => T + wallShift W (W.datum .left + n * r) (W.datum .right + n * r) :=
        funext fun T => shift_wallShift W _ _ _ T
      rw [e4]
      exact hκW W hWv hWK _ _ ν hν1 hν
    have h5 := h4.2.2.2.2 univ B MeasurableSet.univ hB
    rw [preimage_univ, Measure.restrict_univ, lintegral_map hκm haFm] at h5
    rw [Measure.restrict_univ, ← h5, ← Measure.map_apply haFm hB]
    congr 1
    ext T; simp

end one

#print axioms loop_intensity_local
end CriticalFK.P1069
