import CriticalFK.P1591Prob
import CriticalFK.P469CornerScale
import CriticalFK.P1644Raw

/-! P1591, part 6: from almost every split of the length 1 to almost every point of the quadrant; the place of the corner path at a fixed
time has a density. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07 F04

def scaleJumps (a : ℝ≥0) (ha : 0 < a) (v : CornerPath) :
    {j // IsJump v j ∧ True} ≃ {j // IsJump (P469.scaleCorner a ha v) j ∧ True} where
  toFun j := ⟨(a * j.1.1, j.1.2), by
    have h := P469.scaleCorner_rescaled a ha v
    refine ⟨⟨mul_pos ha j.2.1.1, (h.lt_life ha _).2 j.2.1.2.1, ?_⟩, trivial⟩
    change sideJump _ j.1.2 (a * j.1.1) ≠ 0
    rw [h.jump ha]; exact mul_ne_zero (by exact_mod_cast ha.ne') j.2.1.2.2⟩
  invFun j := ⟨(a⁻¹ * j.1.1, j.1.2), by
    have h := P469.scaleCorner_rescaled a ha v
    have e : a * (a⁻¹ * j.1.1) = j.1.1 := mul_inv_cancel_left₀ ha.ne' _
    refine ⟨⟨mul_pos (inv_pos.2 ha) j.2.1.1, (h.lt_life ha _).1 (by rw [e]; exact j.2.1.2.1), fun h0 => j.2.1.2.2 ?_⟩, trivial⟩
    have h1 := h.jump ha j.1.2 (a⁻¹ * j.1.1)
    rw [e] at h1
    rw [h1, show sideJump v j.1.2 (a⁻¹ * j.1.1) = 0 from h0, mul_zero]⟩
  left_inv j := Subtype.ext (Prod.ext (inv_mul_cancel_left₀ ha.ne' _) rfl)
  right_inv j := Subtype.ext (Prod.ext (mul_inv_cancel_left₀ ha.ne' _) rfl)

theorem prob_scale (a : ℝ≥0) (ha : 0 < a) (v : CornerPath) (c : ℝ≥0∞) :
    prob c (P469.scaleCorner a ha v) = prob (c / ENNReal.ofReal ((a : ℝ) ^ 2)) v := by
  refine over_jumps (scaleJumps a ha v) (show (0 : ℝ) < a from ha) (fun j => ?_) c
  change |sideJump _ j.1.2 (a * j.1.1)| = _
  rw [(P469.scaleCorner_rescaled a ha v).jump ha, abs_mul, abs_of_pos (show (0 : ℝ) < a from ha)]

theorem above_scale {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (a : ℝ≥0) (ha : 0 < a) (c : ℝ≥0∞) :
    above c ((a : ℝ) • z) = above (c / ENNReal.ofReal ((a : ℝ) ^ 2)) z := by
  unfold above
  rw [← P469.cornerLaw_scale hz a ha, lintegral_map (prob_measurable c) (P469.measurable_scaleCorner a ha)]
  simp only [prob_scale]

/-- The points where the law of the area is right. -/
def Fine (c : ℝ≥0∞) (z : ℝ × ℝ) : Prop := z ∈ positiveQuadrant → above c z = one (c / ENNReal.ofReal ((z.1 + z.2) ^ 2))

theorem fine_meas (c : ℝ≥0∞) : MeasurableSet {z | Fine c z} := by
  have e : {z | Fine c z} = positiveQuadrantᶜ ∪ {z | above c z = one (c / ENNReal.ofReal ((z.1 + z.2) ^ 2))} := by
    ext z; exact imp_iff_not_or
  rw [e]
  refine measurableSet_positiveQuadrant.compl.union (measurableSet_eq_fun (above_measurable c) (one_measurable.comp ?_))
  exact measurable_const.div ((measurable_fst.add measurable_snd).pow_const 2).ennreal_ofReal

theorem fine_line (h : ∀ c, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), above c (u, 1 - u) = one c) (c : ℝ≥0∞) (s : ℝ) :
    ∀ᵐ x : ℝ, Fine c (s - x, x) := by
  rcases le_or_gt s 0 with hs | hs
  · refine .of_forall fun x hx => ?_
    have h1 : 0 < s - x := hx.1
    have h2 : 0 < x := hx.2
    linarith
  · have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (h (c / ENNReal.ofReal (s ^ 2)))
    have hq : Measure.QuasiMeasurePreserving (fun x : ℝ => 1 - s⁻¹ * x) volume volume := by
      have h2 : Measure.QuasiMeasurePreserving (fun x : ℝ => s⁻¹ * x) volume volume := by
        refine ⟨by fun_prop, ?_⟩
        rw [Real.map_volume_mul_left (inv_ne_zero hs.ne')]
        exact Measure.smul_absolutelyContinuous
      exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.comp h2
    filter_upwards [hq.ae h1] with x hx hz
    have h3 : 0 < s - x := hz.1
    have h4 : 0 < x := hz.2
    have hu : 1 - s⁻¹ * x ∈ Ioo (0 : ℝ) 1 := by
      have h5 : s⁻¹ * x < 1 := by rw [inv_mul_lt_iff₀ hs]; linarith
      have h6 : 0 < s⁻¹ * x := by positivity
      exact ⟨by linarith, by linarith⟩
    have hz' : ((1 - s⁻¹ * x, 1 - (1 - s⁻¹ * x)) : ℝ × ℝ) ∈ positiveQuadrant := ⟨hu.1, sub_pos.2 hu.2⟩
    have e : ((s - x, x) : ℝ × ℝ) = ((⟨s, hs.le⟩ : ℝ≥0) : ℝ) • ((1 - s⁻¹ * x, 1 - (1 - s⁻¹ * x)) : ℝ × ℝ) := by
      apply Prod.ext
      · change s - x = s * (1 - s⁻¹ * x); field_simp
      · change x = s * (1 - (1 - s⁻¹ * x)); field_simp; ring
    have e2 : s - x + x = s := by ring
    change above c (s - x, x) = one (c / ENNReal.ofReal ((s - x + x) ^ 2))
    rw [e2, e]
    exact (above_scale hz' ⟨s, hs.le⟩ hs c).trans (hx hu)

theorem fine_plane (h : ∀ c, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), above c (u, 1 - u) = one c) (c : ℝ≥0∞) :
    ∀ᵐ z : ℝ × ℝ, Fine c z := by
  have hp : MeasurePreserving (fun z : ℝ × ℝ => (z.1 - z.2, z.2)) (volume.prod volume) (volume.prod volume) := measurePreserving_sub_prod volume volume
  have hm := hp.measurable (fine_meas c)
  have h1 : ∀ᵐ p ∂((volume : Measure ℝ).prod volume), Fine c (p.1 - p.2, p.2) := by
    refine (Measure.ae_prod_iff_ae_ae hm).2 (.of_forall fun s => fine_line h c s)
  have h2 : ∀ᵐ z ∂((volume : Measure ℝ).prod volume).map (fun z : ℝ × ℝ => (z.1 - z.2, z.2)), Fine c z :=
    (ae_map_iff hp.measurable.aemeasurable (fine_meas c)).2 h1
  rw [hp.map_eq] at h2
  exact h2

/-- The raw pair at a positive time has a density. -/
theorem raw_density {t : ℝ≥0} (ht : 0 < t) : rawCauchyLaw.map (fun w => w.val t) ≪ (volume : Measure (ℝ × ℝ)) := by
  have hP := raw_law
  have hc : cauchyMeasure 0 (cauchyTimeScale t) ≪ volume := by
    rw [cauchyMeasure_of_scale_ne_zero _ (SmallBall.scale_ne_zero ht)]
    exact withDensity_absolutelyContinuous _ _
  have mt : Measurable fun x : ℝ≥0 → ℝ => x t := measurable_pi_apply t
  have hi : IndepFun (fun w : RawPath => (w.val t).1) (fun w => (w.val t).2) rawCauchyLaw := hP.2.2.2.1.comp mt mt
  have h1 := hP.2.2.2.2.1 t
  have h2 := hP.2.2.2.2.2 t
  have e := (indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable).1 hi
  rw [h1.map_eq, h2.map_eq] at e
  change rawCauchyLaw.map (fun w : RawPath => ((w.val t).1, (w.val t).2)) ≪ _
  rw [e]
  exact hc.prod hc

/-- What holds at almost every point holds for the place of the corner path at a positive time. -/
theorem place_ae {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {t : ℝ≥0} (ht : 0 < t) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (h : ∀ᵐ y : ℝ × ℝ, y ∈ S) : ∀ᵐ v ∂(cornerLaw z).restrict {v | (t : ℝ≥0∞) < v.1}, v.2.val t ∈ S := by
  have me : Measurable fun w : RawPath => w.val t := (measurable_pi_apply t).comp measurable_subtype_coe
  have h1 := corner_int hz t (F := fun x => Sᶜ.indicator 1 (x.val t)) ((measurable_one.indicator hS.compl).comp me)
  have e1 : ∀ x : RawPath, (P145.stopPath t x).val t = x.val t := fun x => by change x.val (min t t) = _; rw [min_self]
  simp only [e1] at h1
  have h2 : ∀ᵐ w ∂rawCauchyLaw, z + w.val t ∈ S := by
    have h3 : ∀ᵐ y : ℝ × ℝ, z + y ∈ S := (measurePreserving_add_left volume z).quasiMeasurePreserving.ae h
    exact ae_of_ae_map me.aemeasurable ((raw_density ht).ae_le h3)
  have h4 : ∫⁻ v in {v | (t : ℝ≥0∞) < v.1}, Sᶜ.indicator 1 (v.2.val t) ∂cornerLaw z = 0 := by
    rw [h1]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h2] with w hw
    change _ * Sᶜ.indicator 1 (z + w.val t) = 0
    rw [indicator_of_notMem (not_not_intro hw), mul_zero]
  have m5 : Measurable fun v : CornerPath => Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v.2.val t) :=
    (measurable_one.indicator hS.compl).comp (me.comp measurable_snd)
  filter_upwards [(lintegral_eq_zero_iff m5).1 h4] with v hv
  by_contra h'
  have hv' : Sᶜ.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v.2.val t) = 0 := hv
  rw [indicator_of_mem (show v.2.val t ∈ Sᶜ from h')] at hv'
  exact one_ne_zero hv'

end CriticalFK.P1591
