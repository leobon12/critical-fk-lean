import CriticalFK.P475Test

/-! P475, part 8: **regular disks of random length.** The regularity of a field is stable under adding constants; so one Borel set of regular
fields has full measure for the critical disks of all lengths, and a critical disk of random length is regular almost surely. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S04 P291
open P88 (moved autM autI)
open MoT.Anc6 (ofStrip)

variable {k : HField}

theorem flat0 : FlatEdge hWin ({0}ᶜ : Set ℝ) := flatW open0

theorem cr_shift (H : CG (U := hWin) {0}ᶜ k) (c : ℝ) : CG (U := hWin) {0}ᶜ (IGBlueprint.shift k c) ∧
    cr (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp c) • cr k := by
  obtain ⟨h1, h2⟩ := cg_add flat0 H (w := fun _ => c) continuousOn_const
  refine ⟨h1, h2.trans ?_⟩
  exact withDensity_const _

theorem moved_shift (g : DiskAut) (k : HField) (c : ℝ) : moved 2 g (IGBlueprint.shift k c) = IGBlueprint.shift (moved 2 g k) c :=
  S08J.chg_shift (P88.conf_act g) k c

theorem Surf.shift (H : Surf k) (c : ℝ) : Surf (IGBlueprint.shift k c) := by
  unfold Surf at H ⊢
  filter_upwards [H] with g hg
  rw [moved_shift]
  obtain ⟨h1, h2⟩ := cr_shift hg.1 c
  refine ⟨h1, fun x => ?_⟩
  rw [h2, Measure.smul_apply, hg.2 x, smul_zero]

theorem Bd_shift (H : Surf k) (c : ℝ) : Bd (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp c) • Bd k := by
  unfold Bd
  rw [half_cr, half_cr, (cr_shift H.own.1 c).2, smul_comm, Measure.map_smul]
  exact P88.measurable_circleMap.aemeasurable

theorem OKf.shift (H : OKf k) (c : ℝ) : OKf (IGBlueprint.shift k c) := by
  obtain ⟨s, hs, h1, h2, h3, h4⟩ := H.len
  refine ⟨H.surf.shift c, Real.exp c * s, mul_pos (Real.exp_pos c) hs, ?_⟩
  rw [Bd_shift H.surf]
  refine ⟨?_, ?_, fun z => ?_, fun O hO hn => ?_⟩
  · rw [Measure.smul_apply, h1, smul_zero]
  · rw [Measure.smul_apply, h2, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos c).le]
  · rw [Measure.smul_apply, h3, smul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' (h4 O hO hn).ne'

theorem okf_shift {c : ℝ} : OKf (IGBlueprint.shift k c) ↔ OKf k := by
  refine ⟨fun H => ?_, fun H => H.shift c⟩
  have := H.shift (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

theorem half_scale {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂shapeLaw 2,
    ofStrip 2 (S04.diskField 2 s ω) = IGBlueprint.shift (ofStrip 2 (S04.diskField 2 1 ω)) (Real.log s) := by
  filter_upwards [P157.perim_pos P149.disk_joint limit_two] with ω h
  have e : S04.diskField 2 s ω = IGBlueprint.shift (S04.diskField 2 1 ω) (Real.log s) := by
    unfold S04.diskField
    rw [P130.shift_shift]
    congr 1
    unfold perimeterShift
    rw [div_self two_ne_zero, one_mul, one_mul, div_div, div_div, Real.log_div hs.ne' h, Real.log_div one_ne_zero h, Real.log_one]
    ring
  rw [e]
  exact S08J.chg_shift S06P9.conf_log _ _

/-- **One Borel set of regular fields for all lengths.** -/
theorem exists_okSet : ∃ A : Set HField, MeasurableSet A ∧ (∀ k ∈ A, OKf k) ∧ ∀ s : ℝ, 0 < s → ∀ᵐ k ∂diskHalfLaw 2 s, k ∈ A := by
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP := P88.half_prob (Or.inr rfl) 1
  have hT : Measurable fun q : HField × ℝ => IGBlueprint.shift q.1 q.2 := S04C3.meas_shift measurable_fst measurable_snd
  obtain ⟨A, h1, h2, h3, h4⟩ := S34J1.exists_inv (ν := (volume : Measure ℝ)) hT (surf_half one_pos) fun k g => okf_shift
  have a2 : ∀ c, ∀ k ∈ A, IGBlueprint.shift k c ∈ A := fun c => by
    refine h4 (fun k => IGBlueprint.shift k c) (fun q => q + c) (measurePreserving_add_right volume c).quasiMeasurePreserving fun k q => ?_
    show IGBlueprint.shift (IGBlueprint.shift k c) q = IGBlueprint.shift k (q + c)
    rw [S04C3.shift_shift, add_comm c]
  refine ⟨A, h1, h2, fun s hs => ?_⟩
  have m := P88.measurable_halfSample 2 s
  refine (ae_map_iff m.aemeasurable h1).2 ?_
  have h5 := ae_of_ae_map (P88.measurable_halfSample 2 1).aemeasurable h3
  filter_upwards [h5, half_scale hs] with ω k1 k2
  have : IGBlueprint.shift (ofStrip 2 (S04.diskField 2 1 ω)) (Real.log s) ∈ A := a2 _ _ k1
  rw [← k2] at this
  exact this

theorem meas_K : Measurable (S05.K 2) := P101.measurable_K (Or.inr rfl)

/-- **A critical disk of random length is regular.** -/
theorem ae_OK_bind {ρ : Measure ℝ} (hρ : ∀ᵐ l ∂ρ, 0 < l) : ∀ᵐ d ∂ρ.bind (S05.K 2), OK d := by
  obtain ⟨A, mA, a1, a2⟩ := exists_okSet
  have mf : Measurable fun d : S05.D => ofStrip 2 d.1.1 := measurable_fst.comp measurable_rd
  have mB : MeasurableSet {d : S05.D | ofStrip 2 d.1.1 ∈ A ∧ d.1 = diskState 2 d.1.1 ∧ ‖d.2‖ = 1} :=
    (mf mA).inter ((measurableSet_eq_fun measurable_fst ((P101.measurable_diskState 2).comp measurable_fst.fst)).inter
      (measurableSet_eq_fun measurable_snd.norm measurable_const))
  have h := P11.ae_bind_of_measurable (P := ρ) meas_K.aemeasurable mB (hρ.mono fun l hl => ae_K_field hl (a2 l hl))
  exact h.mono fun d hd => ⟨a1 _ hd.1, hd.2.1, hd.2.2⟩

end CriticalFK.P475
