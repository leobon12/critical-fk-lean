import CriticalFK.P91Boundary
import CriticalFK.P91Split
import MoT.FullP

/-! P91: the half-plane field of the disk of Section 4 is locally a free field up to both rays, for `0 < γ ≤ 2`;
below the critical value its law is `diskAt γ 2 l` and its boundary measure is a `CircleLength`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal Classical

namespace CriticalFK.P91
open CriticalFK.S04

/-! ## The class of the field -/

theorem stripNoise_lat : stripNoiseLaw.map Prod.snd = gaussField hWin latH :=
  (measurePreserving_snd (μ := twoSided) (ν := gaussField hWin latH)).map_eq

/-- The continuous part of the field on the half-plane. -/
def cpart (γ : ℝ) (c : StripNoise → ℝ) (ω : StripNoise) (z : ℂ) : ℝ :=
  hat 2 (drift γ) ω.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖ + c ω

theorem ofStrip_shape (γ : ℝ) (c : StripNoise → ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    Continuous (hat 2 (drift γ) ω.1) ∧
      ofStrip γ (IGBlueprint.shift (stripShape γ ω) (c ω)) = ω.2 + regular hWin (cpart γ c ω) := by
  filter_upwards [SRO3.ae_good_sample latH] with ω hω
  have hc : Continuous (hat 2 (drift γ) ω.1) := (SRO3.hat_good zero_le_two (drift γ) hω).1
  refine ⟨hc, ?_⟩
  have e : stripShape γ ω = toStrip γ (radField γ (hat 2 (drift γ) ω.1) ω.2) := (S06O2.chg_radField hc γ ω.2).symm
  have h1 : ofStrip γ (IGBlueprint.shift (stripShape γ ω) (c ω)) = IGBlueprint.shift (ofStrip γ (stripShape γ ω)) (c ω) :=
    S08J.chg_shift S06P9.conf_log _ _
  rw [h1, e, S06P9.ofStrip_toStrip]
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
    ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (S03S2.half_nz hz)
  have hr : ContinuousOn (fun z : ℂ => hat 2 (drift γ) ω.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) (points hWin) :=
    (hc.comp_continuousOn hl).sub (continuousOn_const.mul hl)
  unfold radField IGBlueprint.shift
  rw [add_assoc, ← S03S2.reg_add (hr.locallyIntegrableOn hWin.isOpen.measurableSet)
    ((continuous_const.locallyIntegrable).locallyIntegrableOn _)]
  rfl

/-- **The field of the disk is in the class of Section 3 up to both rays**, also at the critical value and after any
random constant is added. -/
theorem edge_law (γ : ℝ) {c : StripNoise → ℝ} (mc : Measurable c) :
    LocGFFEdge hWin {0}ᶜ (stripNoiseLaw.map fun ω => ofStrip γ (IGBlueprint.shift (stripShape γ ω) (c ω))) := by
  have h := ofStrip_shape γ c
  rw [Measure.map_congr (h.mono fun ω hω => hω.2)]
  refine S03S2.locGFFEdge_add (P := stripNoiseLaw) (h := Prod.snd) isOpen_compl_singleton measurable_snd.aemeasurable (fun z => ?_) ?_ ?_
  · unfold cpart
    exact (((measurable_hat 2 (drift γ)).comp (measurable_fst.prodMk measurable_const)).sub_const _).add mc
  · filter_upwards [h] with ω hω
    have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine ({0}ᶜ : Set ℝ)) :=
      ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (S03S2.half_edge hz)
    exact ((hω.1.comp_continuousOn hl).sub (continuousOn_const.mul hl)).add continuousOn_const
  · rw [stripNoise_lat]; exact S03S2.edge_latH

theorem measurable_ofStrip (γ : ℝ) : Measurable (ofStrip γ) := measurable_chg γ S06P9.conf_log

/-! ## Below the critical value -/

section Below
variable {γ s : ℝ}

theorem scale_pos (γ : ℝ) : 0 < boundaryScaleBelow γ := by
  unfold boundaryScaleBelow
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

theorem scale_eq (h : γ ≠ 2) : boundaryScale γ = boundaryScaleBelow γ := ite_eq_right h

theorem shapeLaw_eq (h : γ ≠ 2) : shapeLaw γ = diskTilt γ := ite_eq_right h

theorem diskField_eq (h : γ ≠ 2) (s : ℝ) : S04.diskField γ s = initialDiskField γ (s / boundaryScaleBelow γ) := by
  funext ω
  unfold S04.diskField initialDiskField shapePerimeter initialPerimeter stripLengthInitial
  rw [ite_eq_right h, scale_eq h]

theorem disk_strip (hγ : Subcritical γ) (s : ℝ) :
    (shapeLaw γ).map (S04.diskField γ s) = initialDiskLaw γ (s / boundaryScaleBelow γ) := by
  rw [shapeLaw_eq hγ.2.ne, diskField_eq hγ.2.ne]; rfl

/-- The raw perimeter. -/
def rawLen (γ s : ℝ) : ℝ := gap γ * (s / boundaryScaleBelow γ)

theorem rawLen_pos (hγ : Subcritical γ) (hs : 0 < s) : 0 < rawLen γ s :=
  mul_pos (P90.gap_pos (P90.sub_mem hγ)) (div_pos hs (scale_pos γ))

theorem half_law (hγ : Subcritical γ) (s : ℝ) : diskHalfLaw γ s = diskAt γ 2 (rawLen γ s) := by
  have h1 : Measurable (S04.diskField γ s) := by rw [diskField_eq hγ.2.ne]; exact P90.measurable_field _ _
  have h2 : diskHalfLaw γ s = ((shapeLaw γ).map (S04.diskField γ s)).map (ofStrip γ) :=
    (Measure.map_map (measurable_ofStrip γ) h1).symm
  rw [h2, disk_strip hγ, P90.disk_eq (P90.sub_mem hγ)]
  show ((diskAt γ 2 (rawLen γ s)).map (toStrip γ)).map (ofStrip γ) = _
  rw [Measure.map_map (measurable_ofStrip γ) (show Measurable (toStrip γ) from measurable_chg γ S06O2.conf_exp)]
  have : ofStrip γ ∘ toStrip γ = id := funext fun h => S06P9.ofStrip_toStrip γ h
  rw [this, Measure.map_id]

theorem factor_eq (hγ : Subcritical γ) (hs : 0 < s) :
    (ENNReal.ofReal s)⁻¹ * (ENNReal.ofReal (boundaryScale γ) * (ENNReal.ofReal (gap γ))⁻¹) = (ENNReal.ofReal (rawLen γ s))⁻¹ := by
  have hg := P90.gap_pos (P90.sub_mem hγ)
  have hb := scale_pos γ
  rw [scale_eq hγ.2.ne, ← ENNReal.ofReal_inv_of_pos hs, ← ENNReal.ofReal_inv_of_pos hg, ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), ← ENNReal.ofReal_inv_of_pos (rawLen_pos hγ hs)]
  congr 1
  unfold rawLen
  field_simp

/-- **The two ends are independent samples from the normalized boundary length, given the unmarked disk.** -/
theorem marking_identity (hγ : Subcritical γ) (hs : 0 < s) : MarkingIdentity γ s := by
  intro F G hF hG hfin hinv
  have hR : Zip.Range γ := ⟨(Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans hγ.1, hγ.2⟩
  rw [half_law hγ, Full.prop24_5_given_disk hR (rawLen_pos hγ hs) F G hF hG hfin hinv]
  refine lintegral_congr fun h => ?_
  congr 1
  rw [halfLength_eq hγ.2.ne, ← factor_eq hγ hs]
  set k := ENNReal.ofReal (boundaryScale γ) * (ENNReal.ofReal (gap γ))⁻¹ with hk
  have hkt : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (P90.gap_pos (P90.sub_mem hγ))).ne')
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_const_mul' _ _ hkt]
  ring

/-- Almost every disk has a good boundary measure. -/
theorem below_good (hγ : Subcritical γ) (hs : 0 < s) :
    ∀ᵐ ω ∂shapeLaw γ, CircleLength ((halfLength γ (ofStrip γ (S04.diskField γ s ω))).map bd) s := by
  have hγ' := P90.sub_mem hγ
  have hne := hγ.2.ne
  have hℓ : 0 < s / boundaryScaleBelow γ := div_pos hs (scale_pos γ)
  have hm : Measurable (S04.diskField γ s) := by rw [diskField_eq hne]; exact P90.measurable_field _ _
  -- the total length
  have h1 : ∀ᵐ ω ∂shapeLaw γ, stripBoundaryBelow γ (S04.diskField γ s ω) univ = ENNReal.ofReal (s / boundaryScaleBelow γ) :=
    ae_of_ae_map hm.aemeasurable (by rw [disk_strip hγ]; exact P90.law_total hγ' hℓ)
  -- no atoms and full support
  have mc : Measurable fun ω => perimeterShift γ (s / boundaryScale γ) (shapePerimeter γ ω) := by
    have : shapePerimeter γ = initialPerimeter γ := by
      funext ω; unfold shapePerimeter initialPerimeter stripLengthInitial; rw [ite_eq_right hne]
    rw [this]
    exact ((measurable_const.div (P90.measurable_perimeter γ).ennreal_toReal).log).const_mul (2 / γ)
  have h2 := (S03A5.diffuse_support hγ').2 hWin {0}ᶜ _ S08L.flat_zero (edge_law γ mc)
  have h3 := ae_of_ae_map ((measurable_ofStrip γ).comp hm).aemeasurable h2
  have hac : shapeLaw γ ≪ stripNoiseLaw := by rw [shapeLaw_eq hne]; exact P90.tilt_ac γ
  filter_upwards [h1, hac.ae_le h3] with ω h4 h5
  have hb : (ENNReal.ofReal (boundaryScale γ)) ≠ 0 := by rw [scale_eq hne]; exact (ENNReal.ofReal_pos.2 (scale_pos γ)).ne'
  have hg : (ENNReal.ofReal (gap γ))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have e : halfLength γ (ofStrip γ (S04.diskField γ s ω)) =
      (ENNReal.ofReal (boundaryScale γ) * (ENNReal.ofReal (gap γ))⁻¹) • edgeLen γ {0}ᶜ (ofStrip γ (S04.diskField γ s ω)) := by
    rw [halfLength_eq hne]; congr 1; exact (edgeLen_half γ _ _).symm
  refine circleLength_of (fun x => ?_) (fun O hO hne' hO0 => ?_) ?_
  · rw [e, Measure.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ (h5.1 x)
  · rw [e, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (mul_ne_zero hb hg) (h5.2 O hO0 hO hne').ne'
  · have h6 : halfLength γ (ofStrip γ (S04.diskField γ s ω)) univ = stripLength γ (S04.diskField γ s ω) univ := by
      rw [stripLength_eq, Measure.map_apply P90.measurable_stripBoundary MeasurableSet.univ, preimage_univ]; rfl
    rw [h6]
    unfold stripLength stripLengthInitial
    rw [ite_eq_right hne, Measure.smul_apply, smul_eq_mul, h4, scale_eq hne, ← ENNReal.ofReal_mul (scale_pos γ).le,
      mul_div_cancel₀ _ (scale_pos γ).ne']

end Below

end CriticalFK.P91
