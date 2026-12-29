import CriticalFK.P110Circle

/-! P110: the mollified circle averages of the lateral field of the strip are bounded, uniformly on compact sets of
centres. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P110
open CriticalFK.S04 Lib.N76_1Fin Lib.N76_1CirclePatch Metric Lib.N76_1CircleRead Lib.N76_1ZeroWidth

/-- Locally uniform bounds of the mollified circle averages. -/
def Bnd {U : Window} (h : Fld U) : Prop := ∀ (K : Set ℂ) (r : ℝ), IsCompact K → 0 < r →
  (∀ z ∈ K, closedBall z r ⊆ points U) → ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ z ∈ K, |h (circleTest (U := U) z r j)| ≤ C

theorem room {U : Window} {K : Set ℂ} {r : ℝ} (hK : IsCompact K) (hr : 0 < r)
    (hs : ∀ z ∈ K, closedBall z r ⊆ points U) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, closedBall z (r + δ) ⊆ points U := by
  have hc : IsCompact ((fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ closedBall 0 r)) :=
    (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hsub : (fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ closedBall 0 r) ⊆ points U := by
    rintro _ ⟨p, hp, rfl⟩
    refine hs _ hp.1 ?_
    have := hp.2
    rw [mem_closedBall, dist_zero_right] at this
    simpa [mem_closedBall, dist_eq_norm] using this
  obtain ⟨δ, hδ, hth⟩ := hc.exists_cthickening_subset_open U.isOpen hsub
  refine ⟨δ, hδ, fun z hz => ?_⟩
  rw [add_comm, ← cthickening_closedBall hδ.le hr.le]
  refine (cthickening_subset_of_subset δ fun w hw => ?_).trans hth
  refine ⟨(z, w - z), ⟨hz, ?_⟩, by simp⟩
  simpa [mem_closedBall, dist_eq_norm] using hw

theorem small_scale {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j : ℕ in atTop, ((j : ℝ) + 1)⁻¹ < δ :=
  scales_limit.eventually (Iio_mem_nhds hδ)

theorem bnd_pull {U V : Window} {F : ℂ → ℂ} {h : Fld U} (hh : ChartGood h) (hc : Conf F V U) :
    Bnd (S03F1.comp V F h) := by
  intro K r hK hr hs
  obtain ⟨δ, hδ, hroom⟩ := room hK hr hs
  let K₂ : Set ℂ := (fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ closedBall 0 (δ / 2))
  have hK₂ : IsCompact K₂ := (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hd : ∀ z' ∈ K₂, (z', r) ∈ circleDomain V := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hr, (closedBall_subset_closedBall' ?_).trans (hroom _ hp.1)⟩
    have := hp.2
    rw [mem_closedBall, dist_zero_right] at this
    simp only [dist_eq_norm, add_sub_cancel_left]
    linarith
  have hcont : ContinuousOn (fun z' => rawRead h (curve F z' r)) K₂ :=
    (rawRead_cont hh hc.diff hc.inj hc.maps).comp (f := fun z' : ℂ => (z', r)) (by fun_prop) hd
  obtain ⟨C, hC⟩ := hK₂.exists_bound_of_continuousOn hcont
  obtain ⟨P, p1, p2, p3, p4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (b := fun _ => (0 : ℝ)) hc.diff hc.inj hc.maps
    continuousOn_const
  refine ⟨C, ?_⟩
  filter_upwards [small_scale (half_pos hδ)] with j hj z hz
  have ht : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
  have hρ := hroom z hz
  have hφ : ∀ w, circleTest (U := V) z r j w = circleKernel ((j : ℝ) + 1)⁻¹ (z, r) w :=
    circleTest_apply hr ((closedBall_subset_closedBall (by linarith)).trans hρ)
  have hsup := (Lib.N76_1PushedTest.push_properties hc.diff hc.inj (circleTest (U := V) z r j) (P (circleTest z r j)) (p1 _)
    (p4 _) (fun b => p3 b _) (fun w => by rw [hφ]; exact circleKernel_nonneg ht _ _)
    (by simp_rw [hφ]; exact integral_circleKernel ht z r)).1
  have e : S03F1.comp V F h (circleTest (U := V) z r j) =
      ∫ u, rawRead h (curve F (z + ((j : ℝ) + 1)⁻¹ • u) r) ∂beta := by
    unfold S03F1.comp
    rw [p2, ← smeared hh hc.diff hc.inj hc.maps hr ht (show ((j : ℝ) + 1)⁻¹ + r < r + δ by linarith) hρ _ hφ _ hsup
      fun a => p3 a _]
    simp
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp)
  filter_upwards [ae_beta_mem] with u hu
  refine hC _ ⟨(z, ((j : ℝ) + 1)⁻¹ • u), ⟨hz, ?_⟩, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

theorem bnd_add {U : Window} {h : Fld U} (H : Bnd h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    Bnd (h + regular U u) := by
  intro K r hK hr hs
  obtain ⟨C, hC⟩ := H K r hK hr hs
  obtain ⟨δ, hδ, hroom⟩ := room hK hr hs
  let K₂ : Set ℂ := (fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ closedBall 0 (r + δ))
  have hK₂ : IsCompact K₂ := (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  have hin : ∀ z ∈ K, closedBall z (r + δ) ⊆ K₂ := fun z hz w hw =>
    ⟨(z, w - z), ⟨hz, by simpa [mem_closedBall, dist_eq_norm] using hw⟩, by simp⟩
  have hsub : K₂ ⊆ points U := by
    rintro _ ⟨p, hp, rfl⟩
    refine hroom _ hp.1 ?_
    have := hp.2
    rw [mem_closedBall, dist_zero_right] at this
    simpa [mem_closedBall, dist_eq_norm] using this
  obtain ⟨M, hM⟩ := hK₂.exists_bound_of_continuousOn (hu.mono hsub)
  refine ⟨C + M, ?_⟩
  filter_upwards [hC, small_scale hδ] with j hj hj' z hz
  have hb : closedBall z (r + ((j : ℝ) + 1)⁻¹) ⊆ points U :=
    (closedBall_subset_closedBall (by linarith)).trans (hroom z hz)
  obtain ⟨t1, t2, t3⟩ := S03A2.test_facts hr hb
  rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont hu)]
  refine (abs_add_le _ _).trans (add_le_add (hj z hz) ?_)
  have hi : Integrable fun w => circleTest (U := U) z r j w :=
    (circleTest (U := U) z r j).continuous.integrable_of_hasCompactSupport (circleTest (U := U) z r j).hasCompactSupport
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul M) (ae_of_all _ fun w => ?_)).trans
    (by rw [integral_const_mul, t2, mul_one])
  by_cases hw : w ∈ tsupport (circleTest (U := U) z r j)
  · rw [norm_mul, Real.norm_eq_abs (circleTest (U := U) z r j w), abs_of_nonneg (t1 w)]
    exact mul_le_mul_of_nonneg_right (hM w (hin z hz (closedBall_subset_closedBall (by linarith) (t3 hw)))) (t1 w)
  · rw [image_eq_zero_of_notMem_tsupport hw]; simp

theorem bnd_part (n : ℕ) : ∀ᵐ Y ∂gaussField hWin latH,
    Bnd (S03F1.comp (bigPart n) Complex.exp (restrictField (bigDisk n) Y)) := by
  have : LocallyCompactSpace (points (bigDisk n)) := (bigDisk n).isOpen.locallyCompactSpace
  refine ae_of_ae_map (p := fun h => Bnd (S03F1.comp (bigPart n) Complex.exp h))
    (Lib.N2_3R.measurable_restrictField (bigDisk_le n)).aemeasurable ?_
  exact S03A2.dom_event (A := points (bigDisk n)) (E := id)
    (Good := fun h => Bnd (S03F1.comp (bigPart n) Complex.exp h)) (bigDisk n).isOpen.measurableSet subset_rfl
    subset_closure measurable_id
    (fun h u hu hh => by
      show Bnd (S03F1.comp (bigPart n) Complex.exp (h + regular _ u))
      rw [S03S2.comp_add (conf_bigPart n) h hu]
      exact bnd_add hh (hu.comp (conf_bigPart n).diff.continuousOn (conf_bigPart n).maps))
    (fun Ω _ P Z hZ => by
      have hb : Bornology.IsBounded (points (bigDisk n)) := Metric.isBounded_ball
      have h1 := step_chart (bigDisk n) hb
      have hG := Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded hb) (S03S2.zero_loc (bigDisk n))
      have h2 : P.map Z = gffLaw (bigDisk n) 0 := by
        have := (S03S2.gff_iff_zb.1 hZ).2.map_eq (S03S2.gff_iff_zb.1 hG).2
        rwa [Measure.map_id] at this
      rw [← h2] at h1
      exact (ae_of_ae_map hZ.2.1.aemeasurable h1).mono fun ω h => bnd_pull h (conf_bigPart n))
    (S03S2.domGFF_iff.1 (dom_lat n))

/-- **Uniform bounds of the mollified circle averages of the lateral field.** -/
theorem lat_bnd : ∀ᵐ Y ∂gaussField hWin latH, Bnd (S03F1.comp quantumStrip Complex.exp Y) := by
  filter_upwards [ae_all_iff.2 bnd_part] with Y hY
  intro K r hK hr hs
  have hc : IsCompact ((fun p : ℂ × ℂ => p.1 + p.2) '' (K ×ˢ closedBall 0 r)) :=
    (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
  obtain ⟨n, hn⟩ := bigPart_cover hc (by
    rintro _ ⟨p, hp, rfl⟩
    refine hs _ hp.1 ?_
    have := hp.2
    rw [mem_closedBall, dist_zero_right] at this
    simpa [mem_closedBall, dist_eq_norm] using this)
  have hs' : ∀ z ∈ K, closedBall z r ⊆ points (bigPart n) := fun z hz w hw =>
    hn ⟨(z, w - z), ⟨hz, by simpa [mem_closedBall, dist_eq_norm] using hw⟩, by simp⟩
  obtain ⟨C, hC⟩ := hY n K r hK hr hs'
  obtain ⟨δ, hδ, hroom⟩ := room hK hr hs'
  refine ⟨C, ?_⟩
  filter_upwards [hC, small_scale hδ] with j hj hj' z hz
  have hb : closedBall z (r + ((j : ℝ) + 1)⁻¹) ⊆ points (bigPart n) :=
    (closedBall_subset_closedBall (by linarith)).trans (hroom z hz)
  have e : S03F1.comp (bigPart n) Complex.exp (restrictField (bigDisk n) Y) =
      restrictField (bigPart n) (S03F1.comp quantumStrip Complex.exp Y) := by
    rw [P53.rest_comp S06O2.conf_exp (bigPart_le n)]
    have hc := conf_bigPart n
    exact Lib.N25_6.pullAdd_restrict_domain (bigDisk_le n) hc.diff hc.inj hc.maps continuousOn_const Y
  have h1 := hj z hz
  rw [e, Lib.N2_3R.restrictField_apply (bigPart_le n)] at h1
  convert h1 using 3
  ext w
  rw [S03F1.asTest_apply (bigPart_le n), circleTest_apply hr hb, circleTest_apply hr (hb.trans (bigPart_le n))]

end CriticalFK.P110
