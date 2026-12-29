import CriticalFK.P130Critical
import CriticalFK.P90Strip
import CriticalFK.S04DefsLimits
import MoT.Sk03JoinD
import MoT.S03S2F
import CriticalFK.P53BoundaryWeyl
import IGBlueprint.Lib.N76_1VagueReader

/-! P130: the lateral field of the strip is stationary, and the fields of the disk are the lateral field plus a random
continuous function; both are locally free fields. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P130
open CriticalFK.S04

instance : IsProbabilityMeasure stripNoiseLaw := by unfold stripNoiseLaw; infer_instance

/-- The lateral field on the strip. -/
def lat (ω : StripNoise) : StripField := S03F1.comp quantumStrip Complex.exp ω.2

/-- Translation. -/
def tr (k : ℤ) (h : StripField) : StripField := chg 2 quantumStrip (fun z => z + (k : ℂ)) h

theorem conf_tr (k : ℤ) : Conf (fun z : ℂ => z + (k : ℂ)) quantumStrip quantumStrip := by
  refine ⟨(differentiable_id.add_const _).differentiableOn, (add_left_injective _).injOn, fun z hz => ?_⟩
  have h := S06O2.mem_strip.1 hz
  exact S06O2.mem_strip.2 (by simpa using h)

theorem deriv_tr (k : ℤ) (z : ℂ) : deriv (fun z : ℂ => z + (k : ℂ)) z = 1 := by simp

theorem measurable_lat : Measurable lat := (S03F1.measurable_comp S06O2.conf_exp).comp measurable_snd

theorem measurable_tr (k : ℤ) : Measurable (tr k) := measurable_chg 2 (conf_tr k)

theorem tr_comp (k : ℤ) (Y : HField) : tr k (S03F1.comp quantumStrip Complex.exp Y) =
    S03F1.comp quantumStrip Complex.exp (S03F1.comp hWin (mulChart (Real.exp k)) Y) := by
  have h1 := conf_tr k
  have h2 := S06O2.conf_exp
  have h3 := conf_mul_half (Real.exp_pos (k : ℝ))
  have c0 : ∀ W : Window, ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points W) := fun _ => continuousOn_const
  unfold tr S03F1.comp chg
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp h2.diff h2.inj h2.maps (c0 _) h1.diff h1.inj h1.maps
      (h1.corr_cont 2) Y,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp h3.diff h3.inj h3.maps (c0 _) h2.diff h2.inj h2.maps (c0 _) Y]
  refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window Y (fun z _ => ?_) fun z _ => ?_
  · simp [mulChart, Complex.exp_add, mul_comm]
  · simp [corr]

theorem law_tr (k : ℤ) : stripNoiseLaw.map (fun ω => tr k (lat ω)) = stripNoiseLaw.map lat := by
  have hs := Sk03.text_symm.1 (Real.exp k) (Real.exp_pos _)
  have hc := S03F1.measurable_comp S06O2.conf_exp
  have e : (fun ω => tr k (lat ω)) = (fun Y => S03F1.comp quantumStrip Complex.exp Y) ∘
      (S03F1.comp hWin (mulChart (Real.exp k))) ∘ (Prod.snd : StripNoise → HField) := by
    funext ω; exact tr_comp k ω.2
  have hsnd : stripNoiseLaw.map Prod.snd = gaussField hWin latH := by
    unfold stripNoiseLaw fieldSample
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hm := S03F1.measurable_comp (conf_mul_half (Real.exp_pos (k : ℝ)))
  rw [e, ← Measure.map_map hc (hm.comp measurable_snd), ← Measure.map_map hm measurable_snd, hsnd, hs.2]
  rw [show lat = (fun Y => S03F1.comp quantumStrip Complex.exp Y) ∘ Prod.snd from rfl,
    ← Measure.map_map hc measurable_snd, hsnd]

theorem loc_lat : LocGFF quantumStrip (stripNoiseLaw.map lat) := by
  have hc := S06O2.conf_exp
  have h1 := S03S2.locGFF_chg 1 hc S03S2.loc_latH
  have hsnd : stripNoiseLaw.map Prod.snd = gaussField hWin latH := by
    unfold stripNoiseLaw fieldSample
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [← hsnd, Measure.map_map (measurable_chg 1 hc) measurable_snd] at h1
  have h2 := S03S2.locGFF_add (u := fun _ z => -corr 1 Complex.exp z)
    ((measurable_chg 1 hc).comp measurable_snd).aemeasurable (fun _ => measurable_const)
    (ae_of_all _ fun _ => (hc.corr_cont 1).neg) h1
  refine (congrArg (fun F => LocGFF quantumStrip (stripNoiseLaw.map F)) ?_).mp h2
  funext ω
  obtain ⟨T, h3, -⟩ := S06O2.push_rule hc
  refine Lib.N25_2.fld_ext fun φ => ?_
  show pullAdd quantumStrip Complex.exp (corr 1 Complex.exp) ω.2 φ + regular quantumStrip _ φ =
    pullAdd quantumStrip Complex.exp (fun _ => 0) ω.2 φ
  rw [h3 _ (hc.corr_cont 1), h3 _ continuousOn_const, S06O2.regular_eval (m := fun z => -corr 1 Complex.exp z) (hc.corr_cont 1).neg]
  simp only [neg_mul, integral_neg, zero_mul, integral_zero]
  ring

/-- Continuity of the radial paths. -/
theorem hat_cont (a : ℝ) : ∀ᵐ ω ∂stripNoiseLaw, Continuous (hat 2 a ω.1) := by
  filter_upwards [SRO3.ae_good_sample latH] with ω hω
  exact (SRO3.hat_good zero_le_two a hω).1

theorem measurable_shapePerimeter (γ : ℝ) : Measurable (shapePerimeter γ) := by
  by_cases h : γ = 2
  · subst h
    have e : shapePerimeter 2 = fun ω => boundaryCritical hWin {0}ᶜ (chg 2 hWin Complex.log (stripShape 2 ω)) univ := by
      funext ω
      rw [shapePerimeter, stripLengthInitial, ite_eq_left rfl, stripBoundaryCritical,
        Measure.map_apply P90.measurable_stripBoundary MeasurableSet.univ, preimage_univ]
    rw [e]
    exact (Measure.measurable_coe MeasurableSet.univ).comp
      ((measurable_boundaryCritical S08L.flat_zero).comp
        ((measurable_chg 2 S06P9.conf_log).comp (P90.measurable_stripShape 2)))
  · have e : shapePerimeter γ = initialPerimeter γ := by
      funext ω; rw [shapePerimeter, stripLengthInitial, ite_eq_right h]; rfl
    rw [e]; exact P90.measurable_perimeter γ

/-- The constant of the disk field. -/
def cst (γ : ℝ) (s : StripNoise → ℝ) (ω : StripNoise) : ℝ :=
  perimeterShift γ (s ω / boundaryScale γ) (shapePerimeter γ ω)

theorem measurable_cst (γ : ℝ) {s : StripNoise → ℝ} (hs : Measurable s) : Measurable (cst γ s) := by
  unfold cst perimeterShift
  exact (Real.measurable_log.comp ((hs.div_const _).div (measurable_shapePerimeter γ).ennreal_toReal)).const_mul _

/-- The continuous function which is added to the lateral field. -/
def rad (γ : ℝ) (s : StripNoise → ℝ) (ω : StripNoise) (z : ℂ) : ℝ := hat 2 (drift γ) ω.1 z.re + cst γ s ω

theorem rad_cont (γ : ℝ) (s : StripNoise → ℝ) : ∀ᵐ ω ∂stripNoiseLaw, Continuous (rad γ s ω) := by
  filter_upwards [hat_cont (drift γ)] with ω h
  exact (h.comp Complex.continuous_re).add continuous_const

theorem disk_eq (γ : ℝ) (s : StripNoise → ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    S04.diskField γ (s ω) ω = lat ω + regular quantumStrip (rad γ s ω) := by
  filter_upwards [hat_cont (drift γ)] with ω h
  have h1 : Continuous fun z : ℂ => hat 2 (drift γ) ω.1 z.re := h.comp Complex.continuous_re
  refine Lib.N25_2.fld_ext fun φ => ?_
  show lat ω φ + regular quantumStrip _ φ + regular quantumStrip (fun _ => cst γ s ω) φ = lat ω φ + regular quantumStrip _ φ
  rw [S06O2.regular_eval h1.continuousOn, S06O2.regular_eval continuousOn_const,
    S06O2.regular_eval (m := rad γ s ω) (h1.add continuous_const).continuousOn, add_assoc,
    ← integral_add (S06O2.int_cont_mul h1.continuousOn φ) (S06O2.int_cont_mul continuousOn_const φ)]
  congr 2
  funext z; simp only [rad]; ring

theorem measurable_disk (γ : ℝ) {s : StripNoise → ℝ} (hs : Measurable s) :
    Measurable (fun ω => S04.diskField γ (s ω) ω) := by
  refine S03S2.meas_add (P90.measurable_stripShape γ) ?_
  exact S03S2.meas_reg_cont (u := fun ω _ => cst γ s ω) (fun _ => measurable_cst γ hs) fun _ => continuousOn_const

theorem loc_disk (γ : ℝ) {s : StripNoise → ℝ} (hs : Measurable s) :
    LocGFF quantumStrip (stripNoiseLaw.map (fun ω => S04.diskField γ (s ω) ω)) := by
  rw [Measure.map_congr (disk_eq γ s)]
  refine S03S2.locGFF_add measurable_lat.aemeasurable (fun z => ?_) ((rad_cont γ s).mono fun ω h => h.continuousOn) loc_lat
  exact ((measurable_hat 2 _).comp (measurable_fst.prodMk measurable_const)).add (measurable_cst γ hs)

theorem shape_ac (γ : ℝ) : shapeLaw γ ≪ stripNoiseLaw := by
  unfold shapeLaw
  split_ifs
  · exact Measure.AbsolutelyContinuous.rfl
  · exact withDensity_absolutelyContinuous _ _

end CriticalFK.P130
