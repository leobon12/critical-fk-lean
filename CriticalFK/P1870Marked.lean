import CriticalFK.P1870Cyl
import CriticalFK.P354

/-! P1870: the shift formula on the cylinder, first at a place of the free sampler, then for the field with marks 0, 1, ∞. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 P35 MoT.S03S2 P54 P1433

/-- A shift seen from the ring stays in one slab. -/
theorem slab_width (f : Test deletedPlane) : ∃ T : ℝ≥0, 0 < T ∧ ∀ c ∈ ring, S16.smoothInteriorShift (slabWindow (-T) T) (seen f c) := by
  have h0 : ∀ w ∈ tsupport (f : ℂ → ℝ), w ≠ 0 := fun w hw => (P50.mem_deleted w).1 (f.tsupport_subset hw)
  have hc : ContinuousOn (fun w : ℂ => Real.log ‖w‖) (tsupport (f : ℂ → ℝ)) :=
    ContinuousOn.log continuous_norm.continuousOn fun w hw => norm_ne_zero_iff.2 (h0 w hw)
  obtain ⟨a, ha⟩ := (f.hasCompactSupport : IsCompact (tsupport (f : ℂ → ℝ))).exists_bound_of_continuousOn hc
  let T : ℝ≥0 := ⟨|a| + 2, by positivity⟩
  have hT : (T : ℝ) = |a| + 2 := rfl
  refine ⟨T, by rw [← NNReal.coe_pos, hT]; positivity, fun c hcr => ?_⟩
  have c0 := hcr.2.2
  refine ⟨seen_smooth f c, seen_compact f c0, fun w hw => ?_⟩
  rw [seen_tsupport f c0] at hw
  have hw' : c⁻¹ * w ∈ tsupport (f : ℂ → ℝ) := hw
  have w0 : w ≠ 0 := fun h => h0 _ hw' (by rw [h, mul_zero])
  have h1 : |Real.log ‖c⁻¹ * w‖| ≤ a := ha _ hw'
  rw [norm_mul, norm_inv, Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 c0)) (norm_ne_zero_iff.2 w0), Real.log_inv] at h1
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 := le_abs_self a
  have h5 := hcr.1
  have h6 := hcr.2.1
  rw [P354.points_slab]
  exact ⟨w0, by rw [hT]; linarith, by rw [hT]; linarith⟩

theorem pin_shift {T : ℝ≥0} (hT : 0 < T) {K : ℝ} {q : ℝ × ℝ} (h1 : q.1 < K) (h2 : q.2 < K) {g : ℂ → ℝ}
    (hg : S16.smoothInteriorShift (slabWindow (-T) T) g) : (pin K T q).map (S16.addCylinder g) =
      (pin K T q).withDensity fun k => S16.gaussianLikelihood (S16.shiftEnergy g) (S16.dirichletPairing g k) := by
  have he : ∀ᵐ xy ∂Measure.dirac q, xy.1 < K ∧ xy.2 < K :=
    (ae_dirac_iff ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const))).2
      ⟨h1, h2⟩
  have h := P354.SlabGaussianFormula_of T K (Measure.dirac q) g hT he hg
  simp only [pin_eq hT h1 h2] at h
  exact h.2.2.2.2.1

/-- **The formula at a place of the free sampler.** -/
theorem free_formula {f : Test deletedPlane} (h1f : (1 : ℂ) ∉ tsupport f) {Φ : CylinderField × ℂ → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ k, jr (fun p => Φ (p.1 + regS f p.2, p.2)) k ∂free = ∫⁻ k, jr (fun p => Φ p * Lik (S16.shiftEnergy f) (pr f p)) k ∂free := by
  obtain ⟨T, hT, hs⟩ := slab_width f
  -- one width for both signs
  have tn : tsupport (⇑(-f : Test deletedPlane)) = tsupport (f : ℂ → ℝ) := tsupport_neg (f : ℂ → ℝ)
  have hs2 : ∀ c ∈ ring, S16.smoothInteriorShift (slabWindow (-T) T) (seen (-f) c) := fun c hc => by
    refine ⟨seen_smooth _ c, seen_compact _ hc.2.2, ?_⟩
    rw [seen_tsupport _ hc.2.2, tn, ← seen_tsupport f hc.2.2]
    exact (hs c hc).2.2
  have mL : Measurable fun p => Lik (S16.shiftEnergy f) (pr f p) := (continuous_lik _).measurable.comp (measurable_pr f)
  refine transfer hT (measurable_jr (hΦ.comp (measurable_shifted f))) (measurable_jr (hΦ.mul mL)) fun K => ?_
  filter_upwards [pin_tame hT K] with q hq h1 h2
  have hQ := hq h1 h2
  have key := ring_eq hQ h1f (fun c hc => pin_shift hT h1 h2 (hs c hc)) (fun c hc => pin_shift hT h1 h2 (hs2 c hc)) hΦ
  exact (lintegral_congr_ae (hQ.mono fun k hk => jr_eq _ hk.2)).trans
    (key.trans (lintegral_congr_ae (hQ.mono fun k hk => (jr_eq (fun p => Φ p * Lik (S16.shiftEnergy f) (pr f p)) hk.2).symm)))

/-- The law of sample, point and height. -/
abbrev threeLaw : Measure ((ShapeSample × ℂ) × ℝ) := planeSampleLaw.prod heights

/-- **The formula with three marks.** -/
theorem marked_formula {f : Test deletedPlane} (h1f : (1 : ℂ) ∉ tsupport f) {H : CylinderField → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H (seenAt q.1.1 q.2 q.1.2 + regular deletedPlane f) ∂threeLaw =
      ∫⁻ q, H (seenAt q.1.1 q.2 q.1.2) * Lik (S16.shiftEnergy f) (seenAt q.1.1 q.2 q.1.2 (dirTest f)) ∂threeLaw := by
  have m1 : Measurable fun k : CylinderField => H (k + regular deletedPlane f) := hH.comp (Lib.N25_2.measurable_add_fld _)
  have m2 : Measurable fun k : CylinderField => H k * Lik (S16.shiftEnergy f) (k (dirTest f)) :=
    hH.mul ((continuous_lik _).measurable.comp (MoT.S03F1.measurable_eval _))
  have e1 := ring_free m1
  have e2 := ring_free m2
  have key := free_formula h1f (hH.comp measurable_mulField)
  refine e1.symm.trans (Eq.trans ?_ (key.trans e2))
  refine lintegral_congr fun k => ?_
  unfold jr
  congr 1
  refine lintegral_congr_ae ((cut_mem measurableSet_ring k).mono fun u hu => ?_)
  exact congrArg H (mul_seen k f hu.2.2).symm

end CriticalFK.P1870
