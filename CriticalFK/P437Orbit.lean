import CriticalFK.S41DefsWeld
import MoT.S13R3D
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import Mathlib.Probability.Kernel.RadonNikodym

/-! P437, part 3: "the same surface with curves" is a Borel relation: the orbit measures of the dilations are absolutely continuous. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S05M5
open scoped NNReal ENNReal Real Classical

namespace CriticalFK.P437

variable {n : ℕ}

theorem act_zero (p : Dec hWin n) : act 2 0 p = p := by
  unfold act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]

theorem meas_actx (p : Dec hWin n) : Measurable fun x : ℝ => act 2 x p := measurable_act measurable_id measurable_const

/-- The orbit measure. -/
def orb (n : ℕ) : Kernel (Dec hWin n) (Dec hWin n) where
  toFun p := nu.map fun x => act 2 x p
  measurable' := by
    have hA : Measurable fun q : Dec hWin n × ℝ => act 2 q.2 q.1 := measurable_act measurable_snd measurable_fst
    have h : (fun p : Dec hWin n => nu.map fun x => act 2 x p) = fun p => (nu.map (Prod.mk p)).map fun q : Dec hWin n × ℝ => act 2 q.2 q.1 := by
      funext p; rw [Measure.map_map hA measurable_prodMk_left]; rfl
    rw [h]
    exact (Measure.measurable_map _ hA).comp Measurable.map_prodMk_left

theorem orb_apply (p : Dec hWin n) : orb n p = nu.map fun x => act 2 x p := rfl

instance : IsMarkovKernel (orb n) := ⟨fun p => by rw [orb_apply]; exact (Measure.isProbabilityMeasure_map_iff (meas_actx p).aemeasurable).2 inferInstance⟩

/-- **The same surface**, read on the orbit measures. -/
theorem orb_iff (p q : Dec hWin n) : orb n p ≪ orb n q ↔ ∃ x, p = act 2 x q := by
  have := std_dec (n := n)
  constructor
  · intro h
    set A : Set (Dec hWin n) := (fun x : ℝ => act 2 x q) '' univ
    have hA : ∀ μ : Measure (Dec hWin n), ∀ [IsFiniteMeasure μ], NullMeasurableSet A μ := fun μ _ =>
      InteractingSLE.nullMeasurableSet_image_of_measurable (meas_actx q) MeasurableSet.univ μ
    have h1 : orb n q Aᶜ = 0 := by
      rw [orb_apply, Measure.map_apply₀ (meas_actx q).aemeasurable (hA _).compl]
      convert measure_empty (μ := nu)
      ext x; simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact ⟨x, mem_univ _, rfl⟩
    have h2 : ∀ᵐ z ∂orb n p, z ∈ A := h h1
    obtain ⟨x, y, -, e⟩ := (ae_of_ae_map (meas_actx p).aemeasurable h2).exists
    refine ⟨y - x, ?_⟩
    have e1 : act 2 (-x) (act 2 y q) = act 2 (-x) (act 2 x p) := congrArg _ e
    rw [act_act, act_act, add_neg_cancel, act_zero] at e1
    rw [← e1, sub_eq_add_neg]
  · rintro ⟨x, rfl⟩
    refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
    rw [orb_apply, Measure.map_apply (meas_actx _) hB]
    rw [orb_apply, Measure.map_apply (meas_actx _) hB] at h0
    have h1 : ∀ᵐ y : ℝ, act 2 y q ∉ B := ae_nu.1 (measure_eq_zero_iff_ae_notMem.1 h0)
    refine measure_eq_zero_iff_ae_notMem.2 (ae_nu.2 ?_)
    filter_upwards [(measurePreserving_add_left volume x).quasiMeasurePreserving.ae h1] with y hy
    show act 2 y (act 2 x q) ∉ B
    rw [act_act]; exact hy

/-- The relation is Borel along Borel maps. -/
theorem measurableSet_same {Y : Type} [MeasurableSpace Y] {f g : Y → Dec hWin n} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {y | ∃ x, f y = act 2 x (g y)} := by
  have := std_dec (n := n)
  have h := Kernel.measurableSet_absolutelyContinuous ((orb n).comap f hf) ((orb n).comap g hg)
  convert h using 1
  ext y
  exact (orb_iff (f y) (g y)).symm

end CriticalFK.P437
