import CriticalFK.P91Field
import CriticalFK.P88Canon

/-! P88, part F: the law of the disk field on the half-plane is absolutely continuous
with respect to the law of a free field plus a random function, continuous off zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

/-- The pinned free field with an independent pair of paths. -/
def freeNoise : Measure StripNoise := twoSided.prod (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi))

theorem free_pin : S03F1.IsFree hWin S03F1.kerH (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) id :=
  (S03S2.free_pinned .half S03F1.semi_pin.1).2

instance prob_pin : IsProbabilityMeasure (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) := free_pin.prob

instance prob_noise : IsProbabilityMeasure freeNoise := by unfold freeNoise; infer_instance

theorem free_noise : S03F1.IsFree hWin S03F1.kerH freeNoise Prod.snd := by
  refine ⟨inferInstance, measurable_snd.aemeasurable, fun φ hφ => ?_⟩
  have h := free_pin.char φ hφ
  have h1 : freeNoise.map Prod.snd = gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi) :=
    (measurePreserving_snd (μ := twoSided) (ν := gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi))).map_eq
  rw [← h1, integral_map measurable_snd.aemeasurable] at h
  · exact h
  · exact ((S03F1.continuous_cis.measurable).comp (S03F1.measurable_eval φ)).aestronglyMeasurable

theorem measurable_mass (γ : ℝ) : Measurable fun h : StripField => stripLengthInitial γ h univ := by
  by_cases hγ : γ = 2
  · subst hγ
    have e : (fun h : StripField => stripLengthInitial 2 h univ) =
        fun h => boundaryCritical hWin {0}ᶜ (chg 2 hWin Complex.log h) univ := by
      funext h
      unfold stripLengthInitial
      rw [ite_eq_left rfl]
      unfold stripBoundaryCritical
      rw [Measure.map_apply P90.measurable_stripBoundary MeasurableSet.univ, preimage_univ]
    rw [e]
    exact (Measure.measurable_coe MeasurableSet.univ).comp
      ((measurable_boundaryCritical S08L.flat_zero).comp (measurable_chg 2 S06P9.conf_log))
  · have e : stripLengthInitial γ = stripBoundaryBelow γ := by funext h; exact ite_eq_right hγ
    rw [e]; exact P90.measurable_total γ

/-- The random additive constant of the disk of perimeter `s`. -/
def shiftConst (γ s : ℝ) (ω : StripNoise) : ℝ := perimeterShift γ (s / boundaryScale γ) (shapePerimeter γ ω)

theorem measurable_shiftConst (γ s : ℝ) : Measurable (shiftConst γ s) := by
  have h : Measurable (shapePerimeter γ) := (measurable_mass γ).comp (P90.measurable_stripShape γ)
  exact ((measurable_const.div h.ennreal_toReal).log).const_mul _

/-- The disk field on the half-plane, as a function of the noise. -/
def halfSample (γ s : ℝ) (ω : StripNoise) : HField := chg γ hWin Complex.log (S04.diskField γ s ω)

theorem measurable_diskField (γ s : ℝ) : Measurable (S04.diskField γ s) :=
  S04C3.meas_shift (P90.measurable_stripShape γ) (measurable_shiftConst γ s)

theorem measurable_halfSample (γ s : ℝ) : Measurable (halfSample γ s) :=
  (measurable_chg γ S06P9.conf_log).comp (measurable_diskField γ s)

theorem shape_ac (γ : ℝ) : shapeLaw γ ≪ stripNoiseLaw := by
  unfold shapeLaw; split_ifs
  · exact Measure.AbsolutelyContinuous.refl _
  · exact P90.tilt_ac γ

theorem shape_prob {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) : IsProbabilityMeasure (shapeLaw γ) := by
  rcases hγ with h | rfl
  · rw [P91.shapeLaw_eq h.2.ne]; exact P90.tilt_probability (P90.sub_mem h)
  · rw [shapeLaw, ite_eq_left rfl]; infer_instance

theorem half_prob {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) (s : ℝ) : IsProbabilityMeasure (diskHalfLaw γ s) := by
  have := shape_prob hγ
  exact (Measure.isProbabilityMeasure_map_iff (measurable_halfSample γ s).aemeasurable).2 this

theorem half_fin (γ s : ℝ) : SFinite (diskHalfLaw γ s) := by
  have : SFinite (shapeLaw γ) := by
    unfold shapeLaw; split_ifs
    · infer_instance
    · unfold diskTilt; infer_instance
  unfold diskHalfLaw; infer_instance

theorem measurable_eval2 {R : HField → C(ℝ, ℝ)} (mR : Measurable R) : Measurable fun p : HField × ℝ => R p.1 p.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (x : ℝ) (k : HField) => R k x)
    (fun k => (R k).continuous) (fun x => S03S2.meas_path mR x)
  exact h.comp measurable_swap

/-- **The representation.** -/
theorem half_rep (γ s : ℝ) : ∃ w : StripNoise → ℂ → ℝ, (Measurable fun p : StripNoise × ℂ => w p.1 p.2) ∧
    (∀ᵐ ω ∂freeNoise, ContinuousOn (w ω) ({0}ᶜ : Set ℂ)) ∧
    diskHalfLaw γ s ≪ freeNoise.map fun ω => ω.2 + regular hWin (w ω) := by
  obtain ⟨R, mR, hR⟩ := S03S2.lat_half
  have cR : ∀ k, ContinuousOn (fun z : ℂ => -(R k (Real.log ‖z‖))) ({0}ᶜ : Set ℂ) := fun k => (S03S2.log_cont (R k)).neg
  have hsub : points hWin ⊆ ({0}ᶜ : Set ℂ) := fun z hz => S03S2.half_nz hz
  let T : HField → HField := fun k => k + regular hWin fun z => -(R k (Real.log ‖z‖))
  have mT : Measurable T := S03S2.meas_add measurable_id
    (S03S2.meas_reg_cont (fun z => (S03S2.meas_path mR _).neg) fun k => (cR k).mono hsub)
  let Θ : StripNoise → StripNoise := Prod.map id T
  have mΘ : Measurable Θ := measurable_id.prodMap mT
  have hΘ : freeNoise.map Θ = stripNoiseLaw := by
    have h1 := Measure.map_prod_map twoSided (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) measurable_id mT
    rw [Measure.map_id] at h1
    show (twoSided.prod _).map (Prod.map id T) = twoSided.prod (gaussField hWin latH)
    rw [← h1, hR]
  let c := shiftConst γ s
  have mc : Measurable c := measurable_shiftConst γ s
  let w : StripNoise → ℂ → ℝ := fun ω z => -(R ω.2 (Real.log ‖z‖)) + P91.cpart γ c (Θ ω) z
  have hl : Measurable fun p : StripNoise × ℂ => Real.log ‖p.2‖ := Real.measurable_log.comp measurable_snd.norm
  have hac := ae_of_ae_map (f := Θ) (μ := freeNoise) mΘ.aemeasurable (by rw [hΘ]; exact P91.ofStrip_shape γ c)
  have cl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ : Set ℂ) :=
    ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 hz
  have c1 : ∀ᵐ ω ∂freeNoise, ContinuousOn (P91.cpart γ c (Θ ω)) ({0}ᶜ : Set ℂ) := by
    filter_upwards [hac] with ω hω
    exact ((hω.1.comp_continuousOn cl).sub (continuousOn_const.mul cl)).add continuousOn_const
  refine ⟨w, ?_, ?_, ?_⟩
  · refine ((measurable_eval2 mR).comp (measurable_fst.snd.prodMk hl)).neg.add ?_
    have h1 : Measurable fun p : StripNoise × ℂ => hat 2 (drift γ) (Θ p.1).1 (Real.log ‖p.2‖) :=
      (measurable_hat 2 (drift γ)).comp (measurable_fst.fst.prodMk hl)
    exact (h1.sub (hl.const_mul _)).add (mc.comp (mΘ.comp measurable_fst))
  · filter_upwards [c1] with ω hω
    exact (cR _).add hω
  · have h1 : diskHalfLaw γ s ≪ stripNoiseLaw.map (halfSample γ s) := (shape_ac γ).map (measurable_halfSample γ s)
    rw [← hΘ, Measure.map_map (measurable_halfSample γ s) mΘ] at h1
    refine h1.trans (le_of_eq (Measure.map_congr ?_)).absolutelyContinuous
    filter_upwards [hac, c1] with ω hω h2
    show halfSample γ s (Θ ω) = _
    refine hω.2.trans ?_
    show (ω.2 + regular hWin fun z => -(R ω.2 (Real.log ‖z‖))) + regular hWin (P91.cpart γ c (Θ ω)) = _
    rw [add_assoc, ← S03S2.reg_add (S03S2.loc_cont ((cR _).mono hsub)) (S03S2.loc_cont (h2.mono hsub))]

end CriticalFK.P88
