import CriticalFK.P847Disk
import CriticalFK.P847Plane
import CriticalFK.P847Half
import CriticalFK.P604Plan

/-! P847: `P604.Gap4`. If the moments were not bounded near 2, they would not be bounded along a sequence; but along a subsequence even the
infimum of the masses has a finite negative moment. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.Anc (ballW)
open MoT.S03A9A MoT.Sk03
open scoped ENNReal NNReal
namespace CriticalFK.P847
open S01 S49 P604

variable {g : ℕ → ℝ}

/-- The whole-plane field on the small disk. -/
theorem whole_neg (hg : ∀ n, g n ∈ Ioo (0 : ℝ) 2)
    (hpos : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z₀ r₀)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, imid g z₀ r₀ (Z ω) ≠ 0) :
    ∫⁻ h, imid g z₀ r₀ (restrictField (ballW z₀ r₀) h) ^ (-1 : ℝ) ∂wholePlaneLaw < ⊤ := by
  have hP := P52.wholePlane_probability
  have hr := r₀_pos
  have hBK : Metric.closedBall z₀ (r₀ / 2) ⊆ (ballW z₀ r₀ : Set ℂ) := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨hh', hz, hdec, hharm, -, hzb, a₀, a₁, ha₁, htail⟩ :=
    LQGMetric.DG.L22.dg_lemma22 (U := ballW z₀ r₀) P40.wholePlaneLaw_normalized ball_circle Metric.isBounded_ball
      (isCompact_closedBall z₀ (r₀ / 2)) hBK
  have hzb' : GFF wholePlaneLaw (fun ω => LQGMetric.restrictTo (ballW z₀ r₀) (hz ω)) (fun _ => 0) := S03S2.gff_iff_zb.2 ⟨hP, hzb⟩
  refine P619.neg_of_tail (Y := fun h => imid g z₀ r₀ (LQGMetric.restrictTo (ballW z₀ r₀) (hz h)))
    ((measurable_imid g z₀ r₀).comp hzb.measurable) ha₁ one_pos htail ?_ (mid_neg hr hg hpos hzb' (by norm_num))
  filter_upwards [hharm, ae_all_iff.2 fun n => ae_area (hg n) hzb'] with h ⟨f, hf, hrep⟩ hgood A hA
  have hfc : ContinuousOn f (points (ballW z₀ r₀)) := fun w hw => (hf w hw).1.continuousAt.continuousWithinAt
  have h1 : restrictField (ballW z₀ r₀) h = LQGMetric.restrictTo (ballW z₀ r₀) (hz h) + regular (ballW z₀ r₀) f := by
    rw [P356.restrictTo_eq]
    refine S03S2.fext fun φ => ?_
    rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hfc), ← hrep φ]
    have h2 : h = hh' h + hz h := hdec h
    conv_lhs => rw [h2]
    exact add_comm _ _
  rw [h1]
  refine mul_iInf_le fun n => weyl_low (hg n) (hgood n) hfc measurableSet_ball fun w hw => ?_
  by_contra hc
  exact hA ⟨f, hf, hrep, w, Metric.ball_subset_closedBall hw, not_le.1 hc⟩

/-- The lateral field of the plane on one strip. -/
theorem strip_neg (hg : ∀ n, g n ∈ Ioo (0 : ℝ) 2)
    (hpos : ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW z₀ r₀)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, imid g z₀ r₀ (Z ω) ≠ 0) :
    ∫⁻ Y, istrip g (-3) Y ^ (-(1 / 2) : ℝ) ∂gaussField ⊤ latC < ⊤ := by
  obtain ⟨X, hXm, hXlaw, hLm, hLlaw, hXloc⟩ := P08.pinned_radial
  have mB : Measurable fun h => P08.radialEnvelope (X h) := P08.radialEnvelope_measurable.comp hXm
  have hB : ∫⁻ h, P08.radialEnvelope (X h) ∂P08.pinnedLaw < ⊤ := by
    have := P08.radialEnvelope_finite
    rw [← hXlaw, lintegral_map P08.radialEnvelope_measurable hXm] at this
    exact this.lt_top
  have hGood : ∀ᵐ h ∂P08.pinnedLaw, ∀ n, AreaGood (g n) (restrictField deletedPlane (h - S03F3.radFld ⊤ (X h))) := by
    have h1 := ae_all_iff.2 fun n => P08.lateral_area_good (hg n)
    rw [← hLlaw] at h1
    exact ae_of_ae_map hLm h1
  rw [← hLlaw, lintegral_map' ((measurable_istrip g (-3)).pow_const _).aemeasurable hLm]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun h => P08.radialEnvelope (X h) +
    imid g z₀ r₀ (restrictField (ballW z₀ r₀) h) ^ (-1 : ℝ)) ?_) ?_
  · filter_upwards [hGood, hXloc, ae_lt_top mB hB.ne] with h h1 h2 h3
    have h4 : P08.radialEnvelope (X h) ≠ 0 :=
      ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (P08.le_radialEnvelope (X h) (t := -2) (by constructor <;> norm_num))).ne'
    have h5 : (P08.radialEnvelope (X h))⁻¹ * imid g z₀ r₀ (restrictField (ballW z₀ r₀) h) ≤ istrip g (-3) (h - S03F3.radFld ⊤ (X h)) :=
      mul_iInf_le fun n => by
        rw [mul_comm, ← div_eq_mul_inv]
        exact ENNReal.div_le_of_le_mul' (strip_ge (hg n) (X h) h2 (h1 n))
    have h6 := neg_split (ENNReal.inv_ne_zero.2 h3.ne) (ENNReal.inv_ne_top.2 h4) h5 (q := 1 / 2) (by norm_num)
    rw [inv_inv, show (2 * (1 / 2) : ℝ) = 1 by norm_num, ENNReal.rpow_one] at h6
    exact h6
  · rw [lintegral_add_left mB]
    exact ENNReal.add_lt_top.2 ⟨hB, whole_neg hg hpos⟩

/-- One bound along a subsequence, for all bands. -/
theorem seq_bound (hg : ∀ n, g n ∈ Ioo (0 : ℝ) 2) (hlim : Tendsto g atTop (𝓝[<] (2 : ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (n : ℕ) (s : ℝ), 1 ≤ s →
      ∫⁻ G, normalizedChaos (g (φ n)) (charged (g (φ n)) G) (P604.band s) ^ (-(1 / 4) : ℝ) ∂halfLat ≤ C := by
  obtain ⟨φ, hφ, hpos⟩ := exists_sub (z := z₀) r₀_pos hg hlim
  have hg' : ∀ n, (g ∘ φ) n ∈ Ioo (0 : ℝ) 2 := fun n => hg _
  have hexp := absSum_exp (bnd_nonneg (rad_mem 0).1.le) (sum_bnd (rad_mem 0)) zero_le_one
  refine ⟨φ, hφ, _, ENNReal.add_lt_top.2 ⟨hexp, strip_neg hg' hpos⟩, fun n s hs => ?_⟩
  rw [← latG_law]
  refine (lintegral_map_le _ measurable_latG.aemeasurable).trans ?_
  have mE : Measurable fun ξ : Coef => ENNReal.ofReal (Real.exp (1 * (absSum (bnd (rad 0)) ξ).toReal)) :=
    ((measurable_absSum _).ennreal_toReal.const_mul 1).exp.ennreal_ofReal
  have mS := (measurable_istrip (g ∘ φ) (-s - 1)).pow_const (-(1 / 2) : ℝ)
  have hgood : ∀ᵐ p ∂latSampleLaw, AreaGood (g (φ n)) (restrictField deletedPlane p.1) :=
    (measurePreserving_fst (μ := gaussField ⊤ latC) (ν := coefLaw)).quasiMeasurePreserving.ae (P08.lateral_area_good (hg _))
  refine (lintegral_mono_ae (g := fun p : LatSample => ENNReal.ofReal (Real.exp (1 * (absSum (bnd (rad 0)) p.2).toReal)) +
    istrip (g ∘ φ) (-s - 1) p.1 ^ (-(1 / 2) : ℝ)) ?_).trans ?_
  · filter_upwards [hgood] with p hp
    have h1 := (mul_le_mul_right (iInf_le (fun n => F12.normalizedStripMass ((g ∘ φ) n) (-s - 1) p.1) n) _).trans (half_ge (hg _) hs hp)
    have h2 := neg_split (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top h1 (q := 1 / 4) (by norm_num)
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      show 2 * (absSum (bnd (rad 0)) p.2).toReal * (2 * (1 / 4)) = 1 * (absSum (bnd (rad 0)) p.2).toReal by ring,
      show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num] at h2
    exact h2
  · have mE2 : Measurable fun p : LatSample => ENNReal.ofReal (Real.exp (1 * (absSum (bnd (rad 0)) p.2).toReal)) := mE.comp measurable_snd
    rw [lintegral_add_left mE2]
    refine add_le_add (le_of_eq ?_) ?_
    · exact (measurePreserving_snd (μ := gaussField ⊤ latC) (ν := coefLaw)).lintegral_comp mE
    · exact ((measurePreserving_fst (μ := gaussField ⊤ latC) (ν := coefLaw)).lintegral_comp mS).trans_le
        (istrip_moment hg' (by norm_num) (-3) (-s - 1))

/-- **Uniform negative moment of the area of a unit band.** -/
theorem Gap4_of : P604.Gap4 := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  by_contra hcon
  push Not at hcon
  have hex : ∀ n : ℕ, ∃ γ : ℝ, γ ∈ Ioo (2 - 1 / ((n : ℝ) + 1)) 2 ∧ ∃ s : ℝ, 1 ≤ s ∧
      (n : ℝ≥0∞) < ∫⁻ G, normalizedChaos γ (charged γ G) (P604.band s) ^ (-(1 / 4) : ℝ) ∂halfLat := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨γ, ⟨s, h1, h2⟩, h3⟩ := ((hcon n (ENNReal.natCast_lt_top n)).and_eventually
      (Ioo_mem_nhdsLT (show 2 - 1 / ((n : ℝ) + 1) < 2 by linarith))).exists
    exact ⟨γ, h3, s, h1, h2⟩
  choose g hg s hs hbig using hex
  have hg0 : ∀ n, g n ∈ Ioo (0 : ℝ) 2 := fun n => by
    refine ⟨lt_of_lt_of_le ?_ (hg n).1.le, (hg n).2⟩
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hlim : Tendsto g atTop (𝓝[<] (2 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hg n).2⟩
    have h1 : Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => (hg n).1.le) fun n => (hg n).2.le
  obtain ⟨φ, hφ, C, hC, hb⟩ := seq_bound hg0 hlim
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hC.ne
  have h1 := (hbig (φ n)).trans_le (hb n _ (hs _))
  have h2 : (n : ℝ≥0∞) ≤ (φ n : ℝ≥0∞) := by exact_mod_cast hφ.id_le n
  exact absurd (hn.trans_le h2) (not_lt.2 h1.le)

end CriticalFK.P847
