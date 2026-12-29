import CriticalFK.P1442Orient
import CriticalFK.P486Local
import CriticalFK.S16DefsConformal

/-! P1387: isotopies of the sphere through homeomorphisms: composition, inverse, conjugation, Alexander's trick in the
unit disk, and the family `g(tz)/t` for a plane homeomorphism with derivative one at 0. -/
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval
namespace CriticalFK.P1387

abbrev S := OnePoint ℂ
abbrev Pos (f : S ≃ₜ S) : Prop := S16.PositiveOrientation f

theorem pos_refl : Pos (Homeomorph.refl S) :=
  ⟨⟨fun p => p.2, continuous_snd⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨Homeomorph.refl S, fun _ => rfl⟩⟩

theorem Pos.trans {f g : S ≃ₜ S} (hf : Pos f) (hg : Pos g) : Pos (f.trans g) := by
  obtain ⟨H, h0, h1, hh⟩ := hf
  obtain ⟨K, k0, k1, kk⟩ := hg
  refine ⟨⟨fun p => K (p.1, H p), K.continuous.comp (continuous_fst.prodMk H.continuous)⟩, fun x => ?_, fun x => ?_,
    fun t => ?_⟩
  · change K (0, H (0, x)) = x
    rw [h0, k0]
  · change K (1, H (1, x)) = g (f x)
    rw [h1, k1]
  · obtain ⟨a, ha⟩ := hh t
    obtain ⟨b, hb⟩ := kk t
    exact ⟨a.trans b, fun x => by
      change K (t, H (t, x)) = b (a x)
      rw [ha, hb]⟩

theorem Pos.symm {f : S ≃ₜ S} (hf : Pos f) : Pos f.symm := by
  obtain ⟨H, h0, h1, hh⟩ := hf
  refine ⟨⟨fun p => H (unitInterval.symm p.1, f.symm p.2), H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk (f.symm.continuous.comp continuous_snd))⟩,
    fun x => ?_, fun x => ?_, fun t => ?_⟩
  · change H (unitInterval.symm 0, f.symm x) = x
    rw [unitInterval.symm_zero, h1, f.apply_symm_apply]
  · change H (unitInterval.symm 1, f.symm x) = f.symm x
    rw [unitInterval.symm_one, h0]
  · obtain ⟨a, ha⟩ := hh (unitInterval.symm t)
    exact ⟨f.symm.trans a, fun x => ha _⟩

theorem Pos.conj {f : S ≃ₜ S} (hf : Pos f) (e : S ≃ₜ S) : Pos ((e.symm.trans f).trans e) := by
  obtain ⟨H, h0, h1, hh⟩ := hf
  refine ⟨⟨fun p => e (H (p.1, e.symm p.2)), e.continuous.comp (H.continuous.comp
    (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · change e (H (0, e.symm x)) = x
    rw [h0, e.apply_symm_apply]
  · change e (H (1, e.symm x)) = e (f (e.symm x))
    rw [h1]
  · obtain ⟨a, ha⟩ := hh t
    exact ⟨(e.symm.trans a).trans e, fun x => congrArg e (ha _)⟩

theorem pos_mobius {μ : S ≃ₜ S} (h : ST2.IsMobius μ) : Pos μ := P1442.positive_trans pos_refl h

/-- A family of plane bijections which goes to infinity uniformly is an isotopy of the sphere. -/
theorem pos_of_family {f : I → ℂ → ℂ} (hc : Continuous fun q : I × ℂ => f q.1 q.2)
    (hf : ∀ R : ℝ, ∃ r : ℝ, ∀ t, ∀ z : ℂ, r ≤ ‖z‖ → R < ‖f t z‖) (hb : ∀ t, Function.Bijective (f t))
    (h0 : ∀ z, f 0 z = z) (g : ℂ ≃ₜ ℂ) (h1 : ∀ z, f 1 z = g z) : Pos g.onePointCongr := by
  have hC := P486.extend_continuous hc hf
  refine ⟨⟨_, hC⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (h0 z)
  · induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (h1 z)
  · let F : S → S := fun x => OnePoint.elim x OnePoint.infty (fun z => OnePoint.some (f t z))
    have hF : Continuous F := hC.comp (continuous_const.prodMk continuous_id)
    have hB : Function.Bijective F := by
      constructor
      · intro x y h
        induction x using OnePoint.rec with
        | infty =>
          induction y using OnePoint.rec with
          | infty => rfl
          | coe w => exact absurd h (OnePoint.infty_ne_coe _)
        | coe z =>
          induction y using OnePoint.rec with
          | infty => exact absurd h (OnePoint.coe_ne_infty _)
          | coe w => exact congrArg OnePoint.some ((hb t).1 (OnePoint.coe_injective h))
      · intro y
        induction y using OnePoint.rec with
        | infty => exact ⟨OnePoint.infty, rfl⟩
        | coe w =>
          obtain ⟨z, hz⟩ := (hb t).2 w
          exact ⟨OnePoint.some z, congrArg OnePoint.some hz⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hB) hF, fun x => rfl⟩

/-- **Alexander's trick**: a plane homeomorphism which is the identity off the unit disk. -/
theorem pos_alexander (h : ℂ ≃ₜ ℂ) (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) : Pos h.onePointCongr := by
  let d : ℂ → ℂ := fun z => h z - z
  have hd : Continuous d := h.continuous.sub continuous_id
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, ‖d z‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hd.continuousOn
    refine ⟨max M 0, fun z => ?_⟩
    by_cases hz : ‖z‖ ≤ 1
    · exact (hM z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)
    · simp [d, hh z (not_le.1 hz).le]
  let f : I → ℂ → ℂ := fun t z => z + (t.1 : ℂ) * d (z / (t.1 : ℂ))
  have f0 : ∀ z, f 0 z = z := fun z => by simp [f]
  have ft : ∀ t : I, t ≠ 0 → ∀ z, f t z = (t.1 : ℂ) * h (z / (t.1 : ℂ)) := fun t ht z => by
    have : (t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => ht (Subtype.ext h)
    simp only [f, d]; field_simp; ring
  refine pos_of_family (f := f) ?_ (fun R => ⟨max 1 (R + 1), fun t z hz => ?_⟩) (fun t => ?_) f0 h fun z => ?_
  · refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
    by_cases ht : t = 0
    · subst ht
      refine ContinuousAt.add continuousAt_snd ?_
      change Tendsto _ _ (𝓝 ((((0 : I) : ℝ) : ℂ) * d (z / (((0 : I) : ℝ) : ℂ))))
      rw [show (((0 : I) : ℝ) : ℂ) = 0 by simp, zero_mul]
      refine squeeze_zero_norm (a := fun q : I × ℂ => q.1.1 * M) (fun q => ?_) ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q.1.2.1]
        exact mul_le_mul_of_nonneg_left (hM _) q.1.2.1
      · have : Continuous fun q : I × ℂ => q.1.1 * M := by fun_prop
        simpa using this.tendsto (0, z)
    · have h0 : (t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => ht (Subtype.ext h)
      have h1 : ContinuousAt (fun q : I × ℂ => (q.1.1 : ℂ)) (t, z) := by fun_prop
      exact continuousAt_snd.add (h1.mul (ContinuousAt.comp (f := fun q : I × ℂ => q.2 / (q.1.1 : ℂ))
        hd.continuousAt (continuousAt_snd.div h1 h0)))
  · have h1 : f t z = z := by
      by_cases ht : t = 0
      · rw [ht, f0]
      · have h0 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
        have : d (z / (t.1 : ℂ)) = 0 := by
          refine sub_eq_zero.2 (hh _ ?_)
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, one_le_div h0]
          exact t.2.2.trans ((le_max_left _ _).trans hz)
        simp [f, this]
    rw [h1]
    linarith [(le_max_right 1 (R + 1)).trans hz]
  · by_cases ht : t = 0
    · subst ht
      rw [show f 0 = id from funext f0]; exact Function.bijective_id
    · have h0 : (t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => ht (Subtype.ext h)
      rw [show f t = fun z => (t.1 : ℂ) * h ((t.1 : ℂ)⁻¹ * z) from funext fun z => by rw [ft t ht, div_eq_inv_mul]]
      exact ((Homeomorph.mulLeft₀ _ h0).bijective.comp h.bijective).comp
        (Homeomorph.mulLeft₀ _ (inv_ne_zero h0)).bijective
  · rw [ft 1 one_ne_zero]; simp

/-- A plane homeomorphism with derivative one at its fixed point 0. -/
theorem pos_deriv_one (g : ℂ ≃ₜ ℂ) (h0 : g 0 = 0) (hd : HasDerivAt g 1 0) : Pos g.onePointCongr := by
  refine pos_of_family (f := fun t z => P486.scale g 1 t.1 z)
    ((P486.scale_continuous g.continuous h0 hd).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (fun R => ?_) (fun t => ?_) (fun z => by simp [P486.scale]) g fun z => by simp [P486.scale]
  · obtain ⟨r, hr⟩ := P486.scale_far g h0 hd one_ne_zero R
    exact ⟨r, fun t z hz => hr t.1 t.2 z hz⟩
  · by_cases ht : t.1 = 0
    · rw [show (fun z => P486.scale g 1 t.1 z) = id from funext fun z => by simp [P486.scale, ht]]
      exact Function.bijective_id
    · have h1 : (t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
      rw [show (fun z => P486.scale g 1 t.1 z) = fun z => (t.1 : ℂ)⁻¹ * g ((t.1 : ℂ) * z) from
        funext fun z => by simp [P486.scale, ht, div_eq_inv_mul]]
      exact ((Homeomorph.mulLeft₀ _ (inv_ne_zero h1)).bijective.comp g.bijective).comp (Homeomorph.mulLeft₀ _ h1).bijective

/-- A plane homeomorphism with a complex derivative `a ≠ 0` at its fixed point 0. -/
theorem pos_deriv (g : ℂ ≃ₜ ℂ) {a : ℂ} (ha : a ≠ 0) (h0 : g 0 = 0) (hd : HasDerivAt g a 0) :
    Pos g.onePointCongr := by
  let m : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ a ha
  have hm : Pos m.onePointCongr := pos_mobius ⟨a, 0, 0, 1, by simpa using ha, fun p => by
    rw [← P1442.act_fractional]
    induction p using OnePoint.rec with
    | infty => rw [P1442.act_fractional]; simp [ST2.fractional, IGBlueprint.pole]
    | coe z => rw [P1442.act_fractional]; simp [ST2.fractional, IGBlueprint.pt]; rfl⟩
  have h1 : Pos (m.symm.trans g).onePointCongr := by
    refine pos_deriv_one _ ?_ ?_
    · change g (a⁻¹ * 0) = 0
      rw [mul_zero, h0]
    · have h2 : HasDerivAt (fun z : ℂ => a⁻¹ * z) a⁻¹ 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul a⁻¹
      have h3 : HasDerivAt g a (a⁻¹ * 0) := by rwa [mul_zero]
      have h4 := h3.comp (0 : ℂ) h2
      rwa [mul_inv_cancel₀ ha] at h4
  convert hm.trans h1 using 1
  ext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg OnePoint.some (by
      change g z = g (m.symm (m z)); rw [m.symm_apply_apply])

/-- A continuous bijection of the plane which is the identity off the unit disk is a homeomorphism. -/
theorem exists_homeo {h : ℂ → ℂ} (hc : Continuous h) (hb : Function.Bijective h) (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) :
    ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = h z := by
  have hp : IsProperMap h := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hc, tendsto_id.congr' ?_⟩
    filter_upwards [(isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact] with z hz
    exact (hh z (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le).symm
  exact ⟨(Equiv.ofBijective h hb).toHomeomorphOfContinuousClosed hc hp.isClosedMap, fun _ => rfl⟩

end CriticalFK.P1387
