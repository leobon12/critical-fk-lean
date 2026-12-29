import CriticalFK.P760Kernel
import CriticalFK.P613Disk

/-! P760: the sampled side is a side of the core (deterministic), and the law of the moved root. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P760
open S04 S49 P621
open ST3 (LoopCollection Occurrence occurrenceLoop mapCollection)
attribute [local irreducible] chg

/-- What is used of a marked disk. -/
def Read (d : DiskState × ℂ) : Prop := ‖d.2‖ < 1 ∧ d.1 = diskState 2 d.1.1 ∧
  (circleLen 2 (discOf 2 d)).map (rootMap d.2) = (d.1.2.2 : Measure ℂ) ∧
  (S41.area 2 (discOf 2 d)).map (rootMap d.2) = (d.1.2.1 : Measure ℂ)

theorem marked_read {l : ℝ} (hl : 0 < l) : ∀ᵐ d ∂markedDisk 2 l, Read d := by
  filter_upwards [(P601.chart_critical hl).2, P601.marked_lift (P601.critical_ready hl)] with d h1 h2
  exact ⟨h1.1, h2.1, h1.2.1, h1.2.2⟩

theorem finiteLabel_eq {h : PField} {l : ℝ} (H : CircleLength (circleLen 2 h) l) (u : ℝ) :
    (P601.finiteLabel u h : ℂ) = label 2 h u := by
  haveI := P91.CircleLength.finite H
  change boundaryLabel (finiteVersion (circleLen 2 h) : Measure ℂ) 1 u = _
  rw [P91.finiteVersion_coe]
  rfl

theorem measure_back {ν ν' μ : Measure ℂ} {w z : ℂ} (hw : ‖w‖ = 1)
    (h : ν'.map (fun v => w * v) = ν) (h' : ν'.map (rootMap z) = μ) :
    ν.map (fun v => rootMap z (v / w)) = μ := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  have hr : Measurable (rootMap z) :=
    P601.measurable_rootMap.comp (measurable_const.prodMk measurable_id)
  have hq : Measurable fun v : ℂ => rootMap z (v / w) := hr.comp (measurable_id.div_const w)
  rw [← h, Measure.map_map hq (measurable_const_mul w), ← h']
  congr 1
  funext v
  exact congrArg (rootMap z) (mul_div_cancel_left₀ v hw0)

/-- The deterministic part. -/
theorem side_of {T : ℝ × PField → DiskState × ℂ} {l : ℝ} {h : PField} {Γ : LoopCollection} {s : Seed}
    (H : CircleLength (circleLen 2 h) l) (R : Turns h) (hr : Read (disk T h s))
    (hd : discOf 2 (disk T h s) = turnRoot (s.2, h)) (hs : Γ.IsSimpleDisjoint)
    (hi : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ S43.disk 1) :
    SideOf 1 (h, Γ) (side T ((h, Γ), s)).1 (side T ((h, Γ), s)).2.2 (disk T h s).2 s.2 := by
  have hl := finiteLabel_eq H s.2
  have hw : ‖label 2 h s.2‖ = 1 := hl ▸ (P601.finiteLabel s.2 h).2
  have hf : discOf 2 (disk T h s) = chg 2 pWin (fun v => label 2 h s.2 * v) h :=
    hd.trans (P601.moveVersion_eq H s.2)
  obtain ⟨hz, h1, h2, h3⟩ := hr
  rw [hf] at h2 h3
  refine ⟨hz, h1, ?_, ?_, ?_, ?_⟩
  · change discOf 2 (disk T h s) = _
    rw [hf, Real.log_one, zero_div, neg_zero, S09B2A.shift_zero]
    rfl
  · rw [inv_one, ENNReal.ofReal_one, one_smul]
    exact (measure_back hw (R _ hw).2 h3).symm
  · rw [Real.sqrt_one, inv_one, ENNReal.ofReal_one, one_smul]
    exact (measure_back hw (R _ hw).1 h2).symm
  · have hc := carry_loops (chart T h s) hs hi
    have e1 : ((chart T h s).1 : ℂ) = (disk T h s).2 := inner_eq hz
    have e2 : ((chart T h s).2 : ℂ) = label 2 h s.2 := hl
    rw [e1, e2] at hc
    exact hc

theorem root_law {l : ℝ} (hl : 0 < l) :
    ((coreLaw l).prod seedLaw).map (fun x => (x.2.1, turnRoot (x.2.2, x.1.1))) =
      S08.phaseLaw.prod (discLaw 2 l) := by
  haveI := (P601.disc_basic hl).1
  haveI : SFinite (coreLaw l) := by unfold coreLaw; infer_instance
  have hm : Measurable fun x : Core × Seed => (x.2.1, turnRoot (x.2.2, x.1.1)) :=
    measurable_snd.fst.prodMk (measurable_turnRoot.comp (measurable_snd.snd.prodMk measurable_fst.fst))
  apply Measure.ext_of_lintegral
  intro G hG
  have hF : Measurable fun x : Core × Seed => G (x.2.1, turnRoot (x.2.2, x.1.1)) := hG.comp hm
  have hin : ∀ s : Seed, ∫⁻ x : Core, G (s.1, turnRoot (s.2, x.1)) ∂coreLaw l =
      ∫⁻ h, G (s.1, h) ∂discLaw 2 l := fun s => by
    have h1 : Measurable fun h : PField => G (s.1, h) := hG.comp measurable_prodMk_left
    have h2 : Measurable fun h : PField => G (s.1, turnRoot (s.2, h)) :=
      h1.comp (P601.measurable_moveVersion s.2)
    have h4 : Measurable fun x : Core => G (s.1, turnRoot (s.2, x.1)) := h2.comp measurable_fst
    rw [coreLaw, lintegral_prod _ h4.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
    have h3 := lintegral_map (μ := discLaw 2 l) h1 (P601.measurable_moveVersion s.2)
    rw [P601.moveVersion_law hl s.2] at h3
    exact h3.symm
  have mI : Measurable fun t : ℝ => ∫⁻ h, G (t, h) ∂discLaw 2 l := hG.lintegral_prod_right'
  rw [lintegral_map hG hm, lintegral_prod_symm _ hF.aemeasurable,
    lintegral_prod _ hG.aemeasurable]
  calc
    _ = ∫⁻ s : Seed, ∫⁻ h, G (s.1, h) ∂discLaw 2 l ∂seedLaw := lintegral_congr hin
    _ = _ := by
      have h5 : Measurable fun s : Seed => ∫⁻ h, G (s.1, h) ∂discLaw 2 l := mI.comp measurable_fst
      rw [seedLaw, lintegral_prod _ h5.aemeasurable]
      simp only [lintegral_const, measure_univ, mul_one]

end CriticalFK.P760
