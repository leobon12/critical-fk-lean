import CriticalFK.P181Triple
import CriticalFK.P192Jordan
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Homotopy.Basic

/-! P486: a homeomorphism of the sphere which is complex differentiable with non-zero derivative at one point is homotopic
to the identity. The homotopy is `z ↦ g(tz)/t`, whose value at `t = 0` is the derivative; so no degree is needed. -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P486

/-- Homeomorphisms of the plane: `g(tz)/t`. -/
def scale (g : ℂ → ℂ) (a : ℂ) (t : ℝ) (z : ℂ) : ℂ := if t = 0 then a * z else g (t * z) / t

theorem scale_continuous {g : ℂ → ℂ} {a : ℂ} (hg : Continuous g) (h0 : g 0 = 0) (hd : HasDerivAt g a 0) :
    Continuous fun q : ℝ × ℂ => scale g a q.1 q.2 := by
  -- `g w = w * k w` with `k` continuous
  let k : ℂ → ℂ := dslope g 0
  have hk : Continuous k := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw; exact continuousAt_dslope_same.2 hd.differentiableAt
    · exact (continuousAt_dslope_of_ne hw).2 hg.continuousAt
  have hk0 : k 0 = a := by simp only [k, dslope_same]; exact hd.deriv
  have e : ∀ w, g w = w * k w := fun w => by
    have := sub_smul_dslope g 0 w
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have : (fun q : ℝ × ℂ => scale g a q.1 q.2) = fun q : ℝ × ℂ => q.2 * k (q.1 * q.2) := by
    funext ⟨t, z⟩
    unfold scale
    by_cases ht : t = 0
    · simp only [ht, ite_true, Complex.ofReal_zero, zero_mul, hk0]; ring
    · have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
      simp only [ht, ite_false, e (t * z)]
      field_simp
  rw [this]
  exact continuous_snd.mul (hk.comp ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd))

/-- The scaled maps go to infinity uniformly in `t`. -/
theorem scale_far (g : ℂ ≃ₜ ℂ) {a : ℂ} (h0 : g 0 = 0) (hd : HasDerivAt g a 0) (ha : a ≠ 0) (R : ℝ) :
    ∃ r : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, r ≤ ‖z‖ → R < ‖scale g a t z‖ := by
  let k : ℂ → ℂ := dslope g 0
  have hk : Continuous k := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw; exact continuousAt_dslope_same.2 hd.differentiableAt
    · exact (continuousAt_dslope_of_ne hw).2 g.continuous.continuousAt
  have hk0 : k 0 = a := by simp only [k, dslope_same]; exact hd.deriv
  have e : ∀ w, g w = w * k w := fun w => by
    have := sub_smul_dslope (g : ℂ → ℂ) 0 w
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hkn : ∀ w, k w ≠ 0 := fun w hw => by
    by_cases h : w = 0
    · subst h; exact ha (hk0 ▸ hw)
    · apply h; apply g.injective; rw [h0, e, hw, mul_zero]
  have hcoc : ∀ᶠ w in cocompact ℂ, |R| < ‖g w‖ :=
    (tendsto_norm_cocompact_atTop.comp g.isClosedEmbedding.tendsto_cocompact).eventually_gt_atTop _
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, ∀ w : ℂ, r₁ < ‖w‖ → |R| < ‖g w‖ := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop] at hcoc
    obtain ⟨S, hS, hS'⟩ := mem_comap.1 hcoc
    obtain ⟨r, hr⟩ := mem_atTop_sets.1 hS
    exact ⟨r, fun w hw => hS' (hr _ hw.le)⟩
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) (max r₁ 0)).exists_isMinOn
    ⟨0, by simp⟩ hk.norm.continuousOn
  have hc : 0 < ‖k w₀‖ := norm_pos_iff.2 (hkn _)
  refine ⟨|R| / ‖k w₀‖ + 1, fun t ht z hz => (le_abs_self R).trans_lt ?_⟩
  have hz' : |R| < ‖z‖ * ‖k w₀‖ := by
    have : |R| / ‖k w₀‖ < ‖z‖ := by linarith
    rwa [div_lt_iff₀ hc] at this
  have hzk : ‖k (t * z)‖ ≥ ‖k w₀‖ → |R| < ‖scale g a t z‖ := fun h => by
    have h1 : scale g a t z = z * k (t * z) := by
      unfold scale
      by_cases h2 : t = 0
      · simp only [h2, ite_true, Complex.ofReal_zero, zero_mul, hk0]; ring
      · have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
        simp only [h2, ite_false, e (t * z)]
        field_simp
    rw [h1, norm_mul]
    exact hz'.trans_le (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  by_cases h : ‖(t : ℂ) * z‖ ≤ max r₁ 0
  · exact hzk (hmin (mem_closedBall_zero_iff.2 h))
  · have h2 : t ≠ 0 := by
      rintro rfl
      apply h; simp
    have h3 : |R| < ‖g (t * z)‖ := hr₁ _ ((le_max_left _ _).trans_lt (not_le.1 h))
    unfold scale
    rw [ite_eq_right h2, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h2)
    rw [lt_div_iff₀ ht0]
    nlinarith [ht.2, abs_nonneg R]

/-- A jointly continuous family of plane maps which goes to infinity uniformly extends to the sphere. -/
theorem extend_continuous {f : unitInterval → ℂ → ℂ} (hc : Continuous fun q : unitInterval × ℂ => f q.1 q.2)
    (hf : ∀ R : ℝ, ∃ r : ℝ, ∀ t, ∀ z : ℂ, r ≤ ‖z‖ → R < ‖f t z‖) :
    Continuous fun q : unitInterval × ST3.Sphere =>
      (OnePoint.elim q.2 OnePoint.infty (fun z => OnePoint.some (f q.1 z)) : ST3.Sphere) := by
  refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
  cases z using OnePoint.rec with
  | infty =>
    change Tendsto _ _ (𝓝 (OnePoint.infty : ST3.Sphere))
    rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨r, hr⟩ := hf R
    have hU : {p : unitInterval × ST3.Sphere | p.2 ∉ OnePoint.some '' closedBall (0 : ℂ) r} ∈
        𝓝 (t, (OnePoint.infty : ST3.Sphere)) := by
      refine IsOpen.mem_nhds ?_ ?_
      · exact (((isCompact_closedBall (0 : ℂ) r).image OnePoint.continuous_coe).isClosed.isOpen_compl).preimage
          continuous_snd
      · rintro ⟨w, -, hw⟩
        exact OnePoint.coe_ne_infty w hw
    filter_upwards [hU] with ⟨s, w⟩ hw
    cases w using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w =>
      refine Or.inl ⟨_, fun hmem => ?_, rfl⟩
      have h1 : r ≤ ‖w‖ := by
        by_contra hc'
        exact hw ⟨w, by rw [mem_closedBall_zero_iff]; exact (not_le.1 hc').le, rfl⟩
      exact absurd (hR _ hmem) (not_le.2 (hr s w h1))
  | coe z =>
    have ho : IsOpenEmbedding (Prod.map id (OnePoint.some : ℂ → ST3.Sphere) :
        unitInterval × ℂ → unitInterval × ST3.Sphere) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    have h1 := ho.continuousAt_iff (x := (t, z)) (g := fun q : unitInterval × ST3.Sphere =>
      (OnePoint.elim q.2 OnePoint.infty (fun z => OnePoint.some (f q.1 z)) : ST3.Sphere))
    exact h1.1 (OnePoint.continuous_coe.comp hc).continuousAt

theorem homotopic_plane (g : ℂ ≃ₜ ℂ) {a : ℂ} (h0 : g 0 = 0) (hd : HasDerivAt g a 0) (ha : a ≠ 0) :
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨g.onePointCongr, g.onePointCongr.continuous⟩ := by
  -- from the linear map to `g`
  have h1 : ContinuousMap.Homotopic
      ⟨((Homeomorph.mulLeft₀ a ha).onePointCongr : ST3.Sphere ≃ₜ ST3.Sphere),
        (Homeomorph.mulLeft₀ a ha).onePointCongr.continuous⟩ ⟨g.onePointCongr, g.onePointCongr.continuous⟩ := by
    refine ⟨⟨⟨_, extend_continuous (f := fun t z => scale g a t.1 z)
      ((scale_continuous g.continuous h0 hd).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (fun R => ?_)⟩, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨r, hr⟩ := scale_far g h0 hd ha R
      exact ⟨r, fun t z hz => hr t.1 t.2 z hz⟩
    · cases z using OnePoint.rec with
      | infty => rfl
      | coe z => exact congrArg OnePoint.some (by simp [scale])
    · cases z using OnePoint.rec with
      | infty => rfl
      | coe z => exact congrArg OnePoint.some (by simp [scale])
  -- from the identity to the linear map: `exp (t log a)`
  refine ContinuousMap.Homotopic.trans ⟨⟨⟨_, extend_continuous
    (f := fun t z => Complex.exp (t.1 * Complex.log a) * z) (by fun_prop) (fun R => ?_)⟩,
      fun z => ?_, fun z => ?_⟩⟩ h1
  · obtain ⟨t₀, -, hmin⟩ := isCompact_univ.exists_isMinOn (s := (univ : Set unitInterval)) ⟨0, mem_univ _⟩
      (f := fun t : unitInterval => ‖Complex.exp (t.1 * Complex.log a)‖) (by fun_prop)
    have hc : 0 < ‖Complex.exp (t₀.1 * Complex.log a)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
    refine ⟨|R| / ‖Complex.exp (t₀.1 * Complex.log a)‖ + 1, fun t z hz => (le_abs_self R).trans_lt ?_⟩
    have h2 : |R| / ‖Complex.exp (t₀.1 * Complex.log a)‖ < ‖z‖ := by linarith
    rw [div_lt_iff₀ hc] at h2
    rw [norm_mul]
    have h3 : ‖Complex.exp (t₀.1 * Complex.log a)‖ ≤ ‖Complex.exp (t.1 * Complex.log a)‖ := hmin (mem_univ t)
    nlinarith [norm_nonneg z]
  · cases z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (by simp)
  · cases z using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (by
        have : (((1 : unitInterval) : ℝ) : ℂ) = 1 := by simp
        simp only [this, one_mul, Complex.exp_log ha]; rfl)

#print axioms homotopic_plane
end CriticalFK.P486
