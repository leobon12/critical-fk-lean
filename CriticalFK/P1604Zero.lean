import IGBlueprint.Lib.ExtMillerWuZo
import MoT.S03F4C
import MoT.S03F4J

/-! P1604: Cameron–Martin and the zero-one law for smooth shifts with compact support, for the zero boundary field of
any admissible domain. (`ExtMillerWu.zero_one_of_shift` is the half-plane case.) -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric LQGMetric.MarkovZB
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1604
open IGBlueprint.Lib IGBlueprint.Lib.N27_1Fin IGBlueprint.Lib.N22_1Fin

variable {D : Window}

/-- The zero boundary field. -/
abbrev zb (D : Window) : Measure (Fld D) := gffLaw D 0

theorem zb_gff (hD : ZBAdmissible D) : GFF (zb D) id 0 := N25_2.gff_gffLaw hD locallyIntegrableOn_zero

theorem zb_isGFF (hD : ZBAdmissible D) : IsZeroBoundaryGFF D id (zb D) := N25_2.isZeroBoundaryGFF_gffLaw_zero hD

theorem ctr_zero (φ : Test D) : ctr (0 : ℂ → ℝ) φ = fun h : Fld D => h φ := by
  funext h; simp [ctr]

/-- The reading of the Laplacian is the direction of the shift. -/
theorem dir (hD : ZBAdmissible D) (hne : (points D).Nonempty) (θ : zsSub (D : Set ℂ)) :
    MoT.S03F4.IsDir ⊤ (zb D) (id : Fld D → Fld D) θ.1 (fun h => h (lapU θ)) := by
  have H := MoT.S03F4.zb_cg (zb_isGFF hD)
  have := H.prob
  refine ⟨H.aem _, ⟨fun _ => lapU θ, fun _ => trivial, by simp⟩, fun φ _ => ?_⟩
  have h1 := cov_lap hD hne (zb_gff hD) φ θ
  have m1 : MemLp (fun h : Fld D => h φ) 2 (zb D) := H.memLp (φ := φ) trivial
  have m2 : MemLp (fun h : Fld D => h (lapU θ)) 2 (zb D) := H.memLp (φ := lapU θ) trivial
  rw [ctr_zero, ctr_zero, covariance_eq_sub m1 m2] at h1
  have h2 : ∫ h : Fld D, h φ ∂zb D = 0 := H.mean (φ := φ) trivial
  rw [h2, zero_mul, sub_zero] at h1
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  exact mul_comm _ _

theorem theta_loc (θ : zsSub (D : Set ℂ)) : LocallyIntegrableOn θ.1 (points D) :=
  θ.2.1.continuous.locallyIntegrable.locallyIntegrableOn _

/-- The shift by θ is the change of measure by the reading of its Laplacian. -/
theorem shift_law (hD : ZBAdmissible D) (hne : (points D).Nonempty) (θ : zsSub (D : Set ℂ)) :
    (zb D).map (fun h => h + regular D θ.1) =
      MoT.S03F4.tilt (zb D) (fun h => h (lapU θ)) (∫ h : Fld D, (h (lapU θ)) ^ 2 ∂zb D) := by
  have h := MoT.S03F4.law_field (MoT.S03F4.zb_cg (zb_isGFF hD)) (theta_loc θ) (dir hD hne θ)
  rw [Measure.map_id] at h
  exact h.symm

theorem shift_ac (hD : ZBAdmissible D) (hne : (points D).Nonempty) (θ : zsSub (D : Set ℂ)) :
    (zb D).map (fun h => h + regular D θ.1) ≪ zb D := by
  rw [shift_law hD hne]; exact MoT.S03F4.tilt_ac _ _

/-- **Zero-one law.** -/
theorem zero_one (hD : ZBAdmissible D) (hne : (points D).Nonempty) {A : Set (Fld D)} (hA : MeasurableSet A)
    (hinv : ∀ θ : zsSub (D : Set ℂ), ∀ᵐ h ∂zb D, (h ∈ A ↔ h + regular D θ.1 ∈ A)) : zb D A = 0 ∨ zb D A = 1 := by
  have H := MoT.S03F4.zb_cg (zb_isGFF hD)
  have := H.prob
  have hm : ∀ θ : zsSub (D : Set ℂ), Measurable fun h : Fld D => h (lapU θ) := fun θ => MoT.S03F1.measurable_eval _
  have mom := fun θ : zsSub (D : Set ℂ) => MoT.S03F4.exp_moment (dir hD hne θ).meas ((dir hD hne θ).gauss H)
  have key : ∀ θ : zsSub (D : Set ℂ), ∫ h in A, Real.exp (h (lapU θ)) ∂zb D =
      (zb D A).toReal * ∫ h : Fld D, Real.exp (h (lapU θ)) ∂zb D := fun θ => by
    set E := ∫ h : Fld D, (h (lapU θ)) ^ 2 ∂zb D with hE
    obtain ⟨hi, he⟩ := mom θ
    have h1 : zb D A = MoT.S03F4.tilt (zb D) (fun h => h (lapU θ)) E A := by
      rw [← shift_law hD hne θ, Measure.map_apply (N25_2.measurable_add_fld _) hA]
      exact measure_congr ((hinv θ).mono fun h hh => propext hh)
    have h2 : MoT.S03F4.tilt (zb D) (fun h => h (lapU θ)) E A =
        ENNReal.ofReal (Real.exp (-(E / 2)) * ∫ h in A, Real.exp (h (lapU θ)) ∂zb D) := by
      rw [MoT.S03F4.tilt, withDensity_apply _ hA, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal (hi.const_mul _).restrict (ae_of_all _ fun x => by positivity)]
      refine lintegral_congr fun h => ?_
      rw [MoT.S03F4.dens, sub_eq_neg_add, Real.exp_add]
    have h3 : 0 ≤ ∫ h in A, Real.exp (h (lapU θ)) ∂zb D := integral_nonneg fun _ => (Real.exp_pos _).le
    rw [h1, h2, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le h3), he, mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  refine ExtMillerWu.zero_one_of_lap hD hne locallyIntegrableOn_zero (zb_gff hD) hA fun θ => ?_
  have hlin : ∀ (t : ℝ) (h : Fld D), h (lapU (t • θ)) = t * h (lapU θ) := fun t h => by
    have : lapU (t • θ) = t • lapU θ := DFunLike.ext _ _ fun z => DFunLike.congr_fun (lapT_smul t θ) z
    rw [this, map_smul, smul_eq_mul]
  have hc := ExtMillerWu.char_of_exp (μ := zb D) (S := A) (Λ := fun h => h (lapU θ)) (hm θ)
    (fun t => by simpa only [hlin] using (mom (t • θ)).1) (fun t => by simpa only [hlin] using key (t • θ))
  have h3 : ∫ h, A.indicator (fun _ => (1 : ℂ)) h ∂zb D = ((zb D A).toReal : ℂ) := by
    rw [integral_indicator hA, integral_const, measureReal_restrict_apply_univ, Complex.real_smul, mul_one]; rfl
  have h4 : ∫ h, A.indicator (fun _ => (1 : ℂ)) h * cis (h (lapU θ)) ∂zb D = ∫ h in A, cis (h (lapU θ)) ∂zb D := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    by_cases hh : h ∈ A <;> simp [indicator, hh]
  have h5 : ctr (fun _ => (0 : ℝ)) (lapU θ) = fun h : Fld D => h (lapU θ) := ctr_zero _
  rw [h5, h3]
  exact h4.trans hc

end CriticalFK.P1604
#print axioms CriticalFK.P1604.zero_one
