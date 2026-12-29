import CriticalFK.P472Aut
import CriticalFK.P88Cov
import CriticalFK.P110Mark
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Limit
import CriticalFK.P157Field
import CriticalFK.P104Test

/-! P472, part 3: **an invariant Borel set of good critical surfaces** which has full measure for the critical disks of all perimeters. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P472
open S04 P291
open P88 (moved act autM autI GoodLen)
open MoT.Anc6 (ofStrip)

/-- Good in almost every chart. -/
def Surf4 (k : HField) : Prop := ∀ᵐ g ∂automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 g k) ∧ ∀ x, cr (moved 2 g k) {x} = 0

theorem limit4 : S04.L4_4_limit := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt

theorem surf_one {s : ℝ} (hs : 0 < s) : ∀ᵐ k ∂diskHalfLaw 2 s, Surf4 k := by
  have hP := P88.half_prob (Or.inr rfl) s
  have hQ : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have hg := P88.half_good (Or.inr rfl) hs ((limit4 s hs).2.1.mono fun d hd => hd.1)
  have hE := P88.moved_edge hs (P110.marking limit4 (Or.inr rfl) hs) hg {0}ᶜ
  have : IsProbabilityMeasure (P88.movedLaw 2 s) := P88.moved_prob
  have h1 : ∀ᵐ h ∂P88.movedLaw 2 s, CG (U := hWin) {0}ᶜ h ∧ ∀ x, cr h {x} = 0 := (nice_ae hE).mono fun h H => ⟨H.cg, H.atom⟩
  have h2 := ae_of_ae_map (P88.measurable_moved 2).aemeasurable h1
  have h3 : ∀ᵐ p ∂(diskHalfLaw 2 s).prod automorphismLaw, CG (U := hWin) {0}ᶜ (moved 2 p.2 p.1) ∧ ∀ x, cr (moved 2 p.2 p.1) {x} = 0 := by
    rw [← Measure.prod_swap] at h2
    exact ae_of_ae_map measurable_swap.aemeasurable h2
  exact Measure.ae_ae_of_ae_prod h3

theorem moved_shift (g : DiskAut) (k : HField) (c : ℝ) : moved 2 g (IGBlueprint.shift k c) = IGBlueprint.shift (moved 2 g k) c :=
  S08J.chg_shift (P88.conf_act g) k c

theorem moved_one (k : HField) (g : DiskAut) : moved 2 (autI g) (moved 2 g k) = k := P104.moved_one k g

theorem half_shift5 (k : HField) (c : ℝ) : halfLength 2 (IGBlueprint.shift k c) = ENNReal.ofReal (Real.exp c) • halfLength 2 k := by
  rw [half_eq, half_eq, cr_shift, smul_comm]

theorem GoodLen.shift {k : HField} {s : ℝ} (H : GoodLen 2 s k) (c : ℝ) : GoodLen 2 (Real.exp c * s) (IGBlueprint.shift k c) := by
  refine ⟨?_, fun x => ?_, fun O hO hn => ?_⟩
  · rw [half_shift5, Measure.smul_apply, H.1, smul_eq_mul, ENNReal.ofReal_mul (Real.exp_pos c).le]
  · rw [half_shift5, Measure.smul_apply, H.2.1, smul_zero]
  · rw [half_shift5, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' (H.2.2 O hO hn).ne'

theorem Surf5.shift {k : HField} (H : Surf5 k) (c : ℝ) : Surf5 (IGBlueprint.shift k c) := by
  obtain ⟨s, hs, h⟩ := H
  refine ⟨Real.exp c * s, mul_pos (Real.exp_pos c) hs, ?_⟩
  filter_upwards [h] with g hg
  rw [moved_shift]
  exact ⟨(cg_add flat hg.1 (w := fun _ => c) continuousOn_const).1, GoodLen.shift hg.2 c⟩

theorem surf_shift {k : HField} {c : ℝ} : Surf5 (IGBlueprint.shift k c) ↔ Surf5 k := by
  refine ⟨fun H => ?_, fun H => H.shift c⟩
  have := H.shift (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero'] at this

theorem Surf5.moved {k : HField} (H : Surf5 k) (a : DiskAut) : Surf5 (moved 2 a k) := by
  obtain ⟨s, hs, h⟩ := H
  refine ⟨s, hs, ?_⟩
  filter_upwards [(P88.qmp_left a).ae h] with g hg
  rw [P88.moved_moved]; exact hg

theorem surf_moved {k : HField} {a : DiskAut} : Surf5 (P88.moved 2 a k) ↔ Surf5 k :=
  ⟨fun H => by have := H.moved (autI a); rwa [moved_one] at this, fun H => H.moved a⟩

theorem good_one {s : ℝ} (hs : 0 < s) : ∀ᵐ k ∂diskHalfLaw 2 s, Surf5 k := by
  filter_upwards [surf_one hs, P88.half_good (Or.inr rfl) hs ((limit4 s hs).2.1.mono fun d hd => hd.1)] with k h1 h2
  exact Good4.surf ⟨⟨s, hs, h2⟩, h1⟩

instance : StandardBorelSpace DiskAut :=
  MeasurableSet.standardBorel ((measurableSet_lt measurable_fst.norm measurable_const).inter
    (measurableSet_eq_fun measurable_snd.norm measurable_const))

theorem half_shift {s : ℝ} (hs : 0 < s) : ∀ᵐ ω ∂shapeLaw 2,
    ofStrip 2 (S04.diskField 2 s ω) = IGBlueprint.shift (ofStrip 2 (S04.diskField 2 1 ω)) (Real.log s) := by
  filter_upwards [P157.perim_pos P149.disk_joint limit4] with ω h
  have e : S04.diskField 2 s ω = IGBlueprint.shift (S04.diskField 2 1 ω) (Real.log s) := by
    unfold S04.diskField
    rw [P130.shift_shift]
    congr 1
    unfold perimeterShift
    rw [div_self two_ne_zero, one_mul, one_mul, div_div, div_div, Real.log_div hs.ne' h, Real.log_div one_ne_zero h, Real.log_one]
    ring
  rw [e]
  exact S08J.chg_shift S06P9.conf_log _ _

/-- **The invariant set.** -/
theorem exists_set : ∃ A : Set HField, MeasurableSet A ∧ (∀ k ∈ A, Surf5 k) ∧ (∀ g : DiskAut, ∀ k ∈ A, moved 2 g k ∈ A) ∧
    ∀ s : ℝ, 0 < s → ∀ᵐ ω ∂shapeLaw 2, ofStrip 2 (S04.diskField 2 s ω) ∈ A := by
  have hP := P88.half_prob (Or.inr rfl) 1
  have hQ : IsProbabilityMeasure automorphismLaw := P88.haar_class.1
  have hT : Measurable fun q : HField × (DiskAut × ℝ) => IGBlueprint.shift (moved 2 q.2.1 q.1) q.2.2 :=
    S04C3.meas_shift (Measurable.comp (g := fun p : DiskAut × HField => moved 2 p.1 p.2) (f := fun q : HField × (DiskAut × ℝ) => (q.2.1, q.1))
      (P88.measurable_moved 2) (measurable_snd.fst.prodMk measurable_fst)) measurable_snd.snd
  have : NeZero (automorphismLaw.prod (volume : Measure ℝ)) := ⟨fun h0 => by
    have h1 := congrArg (fun μ : Measure (DiskAut × ℝ) => μ univ) h0
    simp only [← univ_prod_univ, Measure.prod_prod, measure_univ, Real.volume_univ, Measure.coe_zero, Pi.zero_apply, one_mul] at h1
    exact ENNReal.top_ne_zero h1⟩
  obtain ⟨A, h1, h2, h3, h4⟩ := S34J1.exists_inv (ν := automorphismLaw.prod (volume : Measure ℝ)) hT (good_one one_pos) fun k g => by
    show Surf5 (IGBlueprint.shift (moved 2 g.1 k) g.2) ↔ _
    rw [surf_shift, surf_moved]
  have a1 : ∀ g : DiskAut, ∀ k ∈ A, moved 2 g k ∈ A := fun g => by
    refine h4 (moved 2 g) (fun q => (autM g q.1, q.2)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (P88.qmp_left g) (Measure.QuasiMeasurePreserving.id volume)
    · show IGBlueprint.shift (moved 2 q.1 (moved 2 g k)) q.2 = IGBlueprint.shift (moved 2 (autM g q.1) k) q.2
      rw [P88.moved_moved]
  have a2 : ∀ c, ∀ k ∈ A, IGBlueprint.shift k c ∈ A := fun c => by
    refine h4 (fun k => IGBlueprint.shift k c) (fun q => (q.1, q.2 + c)) ?_ fun k q => ?_
    · exact S34J1.quasi_prod (Measure.QuasiMeasurePreserving.id automorphismLaw) (measurePreserving_add_right volume c).quasiMeasurePreserving
    · show IGBlueprint.shift (moved 2 q.1 (IGBlueprint.shift k c)) q.2 = IGBlueprint.shift (moved 2 q.1 k) (q.2 + c)
      rw [moved_shift, S04C3.shift_shift, add_comm c]
  refine ⟨A, h1, h2, a1, fun s hs => ?_⟩
  have h5 : ∀ᵐ ω ∂shapeLaw 2, ofStrip 2 (S04.diskField 2 1 ω) ∈ A := ae_of_ae_map (P88.measurable_halfSample 2 1).aemeasurable h3
  filter_upwards [h5, half_shift hs] with ω k1 k2
  rw [k2]; exact a2 _ _ k1

end CriticalFK.P472
