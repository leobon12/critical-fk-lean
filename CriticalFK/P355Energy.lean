import CriticalFK.P354Potential

/-! P355: the energy and the pairing of sums and differences of smooth shifts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P355
open MoT.S03F1 MoT.S03J1

variable {U V : Window} {f g : ℂ → ℝ}

theorem smooth_mono (h : points U ⊆ points V) (hf : S16.smoothInteriorShift U f) : S16.smoothInteriorShift V f :=
  ⟨hf.1, hf.2.1, hf.2.2.trans h⟩

theorem smooth_add (hf : S16.smoothInteriorShift U f) (hg : S16.smoothInteriorShift U g) :
    S16.smoothInteriorShift U fun z => f z + g z :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, (tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

theorem smooth_neg (hf : S16.smoothInteriorShift U f) : S16.smoothInteriorShift U fun z => -f z := by
  have e : tsupport (fun z => -f z) = tsupport f := by
    unfold tsupport; congr 1; ext z; simp
  exact ⟨hf.1.neg, by rw [HasCompactSupport, e]; exact hf.2.1, by rw [e]; exact hf.2.2⟩

theorem smooth_sub (hf : S16.smoothInteriorShift U f) (hg : S16.smoothInteriorShift U g) :
    S16.smoothInteriorShift U fun z => f z - g z := by
  simpa only [sub_eq_add_neg] using smooth_add hf (smooth_neg hg)

theorem diffAt (hf : S16.smoothInteriorShift U f) (z : ℂ) : DifferentiableAt ℝ f z := hf.1.contDiffAt.differentiableAt (by simp)

theorem cont_dir (hf : S16.smoothInteriorShift U f) (v : ℂ) : Continuous fun z => fderiv ℝ f z v :=
  (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const

theorem supp_dir (hf : S16.smoothInteriorShift U f) (v : ℂ) : HasCompactSupport fun z => fderiv ℝ f z v :=
  hf.2.1.fderiv_apply (𝕜 := ℝ) v

theorem int_sq (hf : S16.smoothInteriorShift U f) :
    Integrable fun z => (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 := by
  have h (v : ℂ) : Integrable fun z => (fderiv ℝ f z v) ^ 2 := by
    refine ((cont_dir hf v).pow 2).integrable_of_hasCompactSupport ?_
    simpa only [pow_two] using (supp_dir hf v).mul_right (f' := fun z => fderiv ℝ f z v)
  exact (h 1).add (h Complex.I)

theorem energy_neg (f : ℂ → ℝ) : S16.shiftEnergy (fun z => -f z) = S16.shiftEnergy f := by
  unfold S16.shiftEnergy
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : fderiv ℝ (fun z => -f z) z = -fderiv ℝ f z := fderiv_neg
  simp only [e, neg_apply, neg_sq]

theorem energy_sub_self (f : ℂ → ℝ) : S16.shiftEnergy (fun z => f z - f z) = 0 := by
  simp [S16.shiftEnergy]

/-- The parallelogram rule. -/
theorem energy_add (hf : S16.smoothInteriorShift U f) (hg : S16.smoothInteriorShift U g) :
    S16.shiftEnergy (fun z => f z + g z) =
      2 * S16.shiftEnergy f + 2 * S16.shiftEnergy g - S16.shiftEnergy fun z => f z - g z := by
  have i1 := int_sq hf
  have i2 := int_sq hg
  have i3 := int_sq (smooth_add hf hg)
  have i4 := int_sq (smooth_sub hf hg)
  have key : (∫ z, (fderiv ℝ (fun z => f z + g z) z 1) ^ 2 + (fderiv ℝ (fun z => f z + g z) z Complex.I) ^ 2) +
      (∫ z, (fderiv ℝ (fun z => f z - g z) z 1) ^ 2 + (fderiv ℝ (fun z => f z - g z) z Complex.I) ^ 2) =
      2 * (∫ z, (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2) +
        2 * ∫ z, (fderiv ℝ g z 1) ^ 2 + (fderiv ℝ g z Complex.I) ^ 2 := by
    rw [← integral_add i3 i4, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have e1 : fderiv ℝ (fun z => f z + g z) z = fderiv ℝ f z + fderiv ℝ g z := fderiv_fun_add (diffAt hf z) (diffAt hg z)
    have e2 : fderiv ℝ (fun z => f z - g z) z = fderiv ℝ f z - fderiv ℝ g z := fderiv_fun_sub (diffAt hf z) (diffAt hg z)
    simp only [e1, e2, add_apply, sub_apply]
    ring
  unfold S16.shiftEnergy
  linear_combination (1 / (2 * Real.pi)) * key

theorem laplace_add (hf : S16.smoothInteriorShift U f) (hg : S16.smoothInteriorShift U g) (z : ℂ) :
    S16.laplace (fun z => f z + g z) z = S16.laplace f z + S16.laplace g z := by
  have h (v : ℂ) : fderiv ℝ (fun w => fderiv ℝ (fun z => f z + g z) w v) z v =
      fderiv ℝ (fun w => fderiv ℝ f w v) z v + fderiv ℝ (fun w => fderiv ℝ g w v) z v := by
    have e : (fun w => fderiv ℝ (fun z => f z + g z) w v) = fun w => fderiv ℝ f w v + fderiv ℝ g w v := by
      funext w
      rw [fderiv_fun_add (diffAt hf w) (diffAt hg w)]; rfl
    have d {k : ℂ → ℝ} (hk : S16.smoothInteriorShift U k) : DifferentiableAt ℝ (fun w => fderiv ℝ k w v) z :=
      ((hk.1.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) le_rfl).clm_apply contDiff_const).contDiffAt.differentiableAt (by simp)
    rw [e, fderiv_fun_add (d hf) (d hg)]; rfl
  unfold S16.laplace
  rw [h, h]; ring

theorem pairing_add (hU : points U ⊆ points deletedPlane) (hf : S16.smoothInteriorShift U f) (hg : S16.smoothInteriorShift U g)
    (h : S01.CylinderField) :
    S16.dirichletPairing (fun z => f z + g z) h = S16.dirichletPairing f h + S16.dirichletPairing g h := by
  have T {k : ℂ → ℝ} (hk : S16.smoothInteriorShift U k) :
      ∃ ψ : Test deletedPlane, (∀ z, ψ z = -(S16.laplace k z) / (2 * Real.pi)) ∧ S16.dirichletPairing k h = h ψ := by
    let K : Test deletedPlane := ⟨k, hk.1, hk.2.1, hk.2.2.trans hU⟩
    exact ⟨dirTest K, fun z => dirTest_neg K z, rfl⟩
  obtain ⟨a, a1, a2⟩ := T hf
  obtain ⟨b, b1, b2⟩ := T hg
  obtain ⟨c, c1, c2⟩ := T (smooth_add hf hg)
  have e : c = a + b := by
    ext z
    change c z = a z + b z
    rw [a1, b1, c1, laplace_add hf hg]; ring
  rw [a2, b2, c2, e, map_add]

end CriticalFK.P355
