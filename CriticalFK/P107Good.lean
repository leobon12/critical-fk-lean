import CriticalFK.P107Root
import CriticalFK.P100CutPoisson
import CriticalFK.P100ProductLaw
import CriticalFK.P101DiskLaw
import CriticalFK.P104Rep
import MoT.S04J0A

/-! P107: almost all disks of the kernel, and all cuts of the Poisson configuration, have a
representative; the cut configuration with all disks replaced by their representatives. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal
namespace CriticalFK.P107
open CriticalFK.S05

theorem sub4 {γ : ℝ} (h : Subcritical γ) : S04.Subcritical γ :=
  ⟨(Real.sqrt_lt' h.1).2 h.2.1, h.2.2⟩

/-- The area of a disk of the kernel is positive and does not charge the circle. -/
theorem disk_area {γ : ℝ} (h : S04.Subcritical γ) (s : ℝ) :
    ∀ᵐ d ∂S04.diskLaw γ s, (d.2.1 : Measure ℂ) (Metric.ball 0 1)ᶜ = 0 ∧ (d.2.1 : Measure ℂ) univ ≠ 0 := by
  have hm : Measurable fun d : S04.DiskState => (d.2.1 : Measure ℂ) := measurable_subtype_coe.comp measurable_snd.fst
  have m1 : MeasurableSet {d : S04.DiskState | (d.2.1 : Measure ℂ) (Metric.ball 0 1)ᶜ = 0 ∧ (d.2.1 : Measure ℂ) univ ≠ 0} :=
    (((Measure.measurable_coe Metric.isOpen_ball.measurableSet.compl).comp hm) (measurableSet_singleton 0)).inter
      (((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 0)).compl
  obtain ⟨A, -, hA, -, hs⟩ := P104.exists_fine h
  refine (ae_map_iff (P91.measurable_sample h s).aemeasurable m1).2 ?_
  filter_upwards [hs s] with ω hω
  have H := hA _ hω
  rw [P104.state_area h H]
  exact ⟨P104.AM_ball _ _, fun h0 => P104.AM_ne H (Measure.measure_univ_eq_zero.1 h0)⟩

theorem K_ok {γ : ℝ} (h : S04.Subcritical γ) {s : ℝ} (hs : 0 < s) : ∀ᵐ d ∂K γ s, Ok d := by
  have h1 := P91.diskLaw_good h hs
  rw [show K γ s = S04.sampledRootLaw γ s from rfl, P91.sampled_eq]
  refine P91.ae_graph _ measurableSet_ok ?_
  filter_upwards [h1, disk_area h s] with d d1 d2
  filter_upwards [P91.lengthProbability_circle d1] with z hz
  exact ⟨⟨hz, d2.1, fun h0 => d2.2 (by
    have : (d.2.1 : Measure ℂ) = 0 := h0
    rw [this]; rfl)⟩, d1.1⟩

theorem K_probability {γ : ℝ} (h : S04.Subcritical γ) {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (K γ s) :=
  have := P91.diskLaw_prob h s
  P91.sampled_prob hs (P91.diskLaw_good h hs)

/-- The atoms without a representative. -/
def badAtoms : Set CutAtom := {a | ¬ Ok a.2.2.2.2}

theorem measurable_disk : Measurable fun a : CutAtom => a.2.2.2.2 := measurable_snd.snd.snd.snd

theorem measurableSet_bad : MeasurableSet badAtoms := (measurable_disk measurableSet_ok).compl

theorem cut_bad {γ : ℝ} (h : Subcritical γ) : allCutIntensity γ badAtoms = 0 := by
  have hK : Measurable (K γ) := P101.measurable_K (Or.inl (sub4 h))
  have h1 : ∀ l > 0, IsProbabilityMeasure (K γ l) := fun l hl => K_probability (sub4 h) hl
  unfold allCutIntensity
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  have mm : Measurable fun a : ℝ × ℝ × S05.D => ((a.1, i, p, a.2.1, a.2.2) : CutAtom) :=
    measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
  rw [Measure.map_apply mm measurableSet_bad]
  have := P100.posKernel_finite hK h1
  have mB : MeasurableSet {q : ℝ × S05.D | ¬ Ok q.2} := (measurable_snd measurableSet_ok).compl
  have e : (fun a : ℝ × ℝ × S05.D => ((a.1, i, p, a.2.1, a.2.2) : CutAtom)) ⁻¹' badAtoms = univ ×ˢ {q : ℝ × S05.D | ¬ Ok q.2} := by
    ext a; simp [badAtoms]
  rw [e]
  unfold markedIntensity
  rw [P100.marked_bind hK h1 p, Measure.prod_prod]
  have z : ((sizeIntensity γ p).bind (Kernel.id ×ₖ P100.posKernel hK)) {q : ℝ × S05.D | ¬ Ok q.2} = 0 := by
    rw [Measure.bind_apply mB (Kernel.measurable _).aemeasurable]
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [P100.ae_size_pos γ p] with l hl
    have := h1 l hl
    have e1 : P100.posKernel hK l = K γ l := ite_eq_left hl
    show (Kernel.id ×ₖ P100.posKernel hK) l _ = 0
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, e1, Measure.map_apply measurable_prodMk_left mB]
    exact ae_iff.1 (K_ok (sub4 h) hl)
  rw [z, mul_zero]

theorem cuts_prob {γ : ℝ} (h : Subcritical γ) (t : ℝ≥0) : IsProbabilityMeasure (poissonCuts γ t) :=
  (P100.forget_law h (P101.measurable_K (Or.inl (sub4 h))) (fun _ hl => K_probability (sub4 h) hl) t).1

/-- **All cuts of the Poisson configuration have a representative.** -/
theorem poisson_ok {γ : ℝ} (h : Subcritical γ) (t : ℝ≥0) : ∀ᵐ c ∂poissonCuts γ t, c badAtoms = 0 := by
  have hK : Measurable (K γ) := P101.measurable_K (Or.inl (sub4 h))
  have h1 : ∀ l > 0, IsProbabilityMeasure (K γ l) := fun l hl => K_probability (sub4 h) hl
  have := P100.tag_sigmaFinite h false
  have := P100.tag_sigmaFinite h true
  set I : Measure CutAtom := (allCutIntensity γ).restrict {a | a.1 ≤ t} with hI
  have sI : SigmaFinite I := by
    have : SigmaFinite (allCutIntensity γ) := by
      have : SigmaFinite ((allCutIntensity γ).map P100.forget) := by rw [P100.forget_intensity hK h1]; infer_instance
      exact SigmaFinite.of_map _ P100.measurable_forget.aemeasurable this
    rw [hI]; infer_instance
  have e : poissonCuts γ t = (poissonSeq I).map pointMeasure := by
    unfold poissonCuts
    exact dite_eq_left (inferInstance : SFinite I)
  have ms : MeasurableSet {c : CutConfiguration | c badAtoms = 0} :=
    (Measure.measurable_coe measurableSet_bad) (measurableSet_singleton 0)
  have h2 : ∀ᵐ a ∂I, a ∉ badAtoms := by
    rw [ae_iff]
    simp only [not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (cut_bad h).le) zero_le
  rw [e]
  refine (ae_map_iff S04J0.measurable_pointMeasure.aemeasurable ms).2 ?_
  filter_upwards [S04J0.ae_points I h2] with r hr
  exact (S04J0.pointMeasure_eq_zero measurableSet_bad).2 hr

/-! ### Canonical cuts -/

def rootAtom (γ : ℝ) (a : CutAtom) : CutAtom := (a.1, a.2.1, a.2.2.1, a.2.2.2.1, root γ a.2.2.2.2)

theorem measurable_rootAtom (γ : ℝ) : Measurable (rootAtom γ) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk (measurable_snd.snd.snd.fst.prodMk
    ((measurable_root γ).comp measurable_disk))))

theorem rootAtom_inv (γ : ℝ) {V : Type} (u : CutAtom → V) : CutInvariant γ fun a => u (rootAtom γ a) :=
  fun t i p l d d' f h1 h2 h3 h4 h5 h6 h7 =>
    congrArg (fun x => u (t, i, p, l, x)) (root_inv γ d d' f h1 h2 h3 h4 h5 h6 h7)

/-- Configurations with the same observations have the same canonical version. -/
theorem canon_same {γ : ℝ} {a b : CutConfiguration} (h : SameCutObservations γ a b) :
    a.map (rootAtom γ) = b.map (rootAtom γ) := by
  refine Measure.ext_of_lintegral _ fun u hu => ?_
  rw [lintegral_map hu (measurable_rootAtom γ), lintegral_map hu (measurable_rootAtom γ)]
  exact h _ (hu.comp (measurable_rootAtom γ)) (rootAtom_inv γ u)

/-- A good configuration has the same observations as its canonical version. -/
theorem same_canon {γ : ℝ} {c : CutConfiguration} (h : c badAtoms = 0) :
    SameCutObservations γ c (c.map (rootAtom γ)) := by
  intro u hu hi
  rw [lintegral_map hu (measurable_rootAtom γ)]
  have h1 : ∀ᵐ a ∂c, Ok a.2.2.2.2 := ae_iff.2 h
  refine lintegral_congr_ae (h1.mono fun a ha => ?_)
  exact (root_equiv ha (hi a.1 a.2.1 a.2.2.1 a.2.2.2.1)).symm

/-- The atoms with a disk of area zero. -/
def nullAtoms : Set CutAtom := {a | (a.2.2.2.2.1.2.1 : Measure ℂ) univ = 0}

theorem measurableSet_null : MeasurableSet nullAtoms :=
  ((Measure.measurable_coe MeasurableSet.univ).comp
    (measurable_subtype_coe.comp measurable_disk.fst.snd.fst)) (measurableSet_singleton 0)

theorem root_null (γ : ℝ) : rootAtom γ ⁻¹' nullAtoms = badAtoms := by
  classical
  ext a
  show ((root γ a.2.2.2.2).1.2.1 : Measure ℂ) univ = 0 ↔ ¬ Ok a.2.2.2.2
  by_cases h : Ok a.2.2.2.2
  · have e : root γ a.2.2.2.2 = rep γ a.2.2.2.2 := ite_eq_left h
    refine iff_of_false (fun h0 => h.1.2.2 ?_) (not_not.2 h)
    rw [e] at h0
    change ((a.2.2.2.2.1.2.1.map (move a.2.2.2.2) : FiniteMeasure ℂ) : Measure ℂ) univ = 0 at h0
    rw [FiniteMeasure.toMeasure_map, Measure.map_apply (measurable_move1 _) MeasurableSet.univ, preimage_univ] at h0
    exact Measure.measure_univ_eq_zero.1 h0
  · have e : root γ a.2.2.2.2 = ((0, 0, 0), 1) := ite_eq_right h
    refine iff_of_true ?_ h
    rw [e]
    show ((0 : FiniteMeasure ℂ) : Measure ℂ) univ = 0
    simp

end CriticalFK.P107
#print axioms CriticalFK.P107.poisson_ok
#print axioms CriticalFK.P107.root_null
#print axioms CriticalFK.P107.same_canon
