import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.IntermediateValue

/-! P104: a centre of a real function under a finite measure: the unique `t` with
`∫ arctan (t + X) dμ = 0`. No moments are needed; it is continuous under dominated convergence. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace CriticalFK.P104

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X : α → ℝ}

/-- The balance function. -/
def bal (μ : Measure α) (X : α → ℝ) (t : ℝ) : ℝ := ∫ x, Real.arctan (t + X x) ∂μ

open Classical in
/-- A point of a set of reals. -/
def some' (S : Set ℝ) : ℝ := if h : S.Nonempty then h.some else 0

/-- The centre. -/
def cen (μ : Measure α) (X : α → ℝ) : ℝ := some' {t | bal μ X t = 0}

theorem arctan_bd (x : ℝ) : ‖Real.arctan x‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs, abs_le]; exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

theorem aes_arctan (hX : AEStronglyMeasurable X μ) (t : ℝ) : AEStronglyMeasurable (fun x => Real.arctan (t + X x)) μ :=
  Real.continuous_arctan.comp_aestronglyMeasurable (hX.const_add t)

theorem integrable_arctan [IsFiniteMeasure μ] (hX : AEStronglyMeasurable X μ) (t : ℝ) :
    Integrable (fun x => Real.arctan (t + X x)) μ :=
  Integrable.of_bound (aes_arctan hX t) (Real.pi / 2) (Eventually.of_forall fun _ => arctan_bd _)

theorem bal_strictMono [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hX : AEStronglyMeasurable X μ) : StrictMono (bal μ X) := by
  intro s t hst
  have hi := (integrable_arctan hX t).sub (integrable_arctan (μ := μ) hX s)
  have h : 0 < ∫ x, (Real.arctan (t + X x) - Real.arctan (s + X x)) ∂μ := by
    refine (integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.2 (Real.arctan_mono (by linarith))) hi).2 ?_
    have e : Function.support (fun x => Real.arctan (t + X x) - Real.arctan (s + X x)) = univ :=
      eq_univ_of_forall fun x => (sub_pos.2 (Real.arctan_strictMono (by linarith))).ne'
    rw [e]; exact pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 hμ)
  rw [integral_sub (integrable_arctan hX t) (integrable_arctan hX s)] at h
  exact sub_pos.1 h

theorem bal_continuous [IsFiniteMeasure μ] (hX : AEStronglyMeasurable X μ) : Continuous (bal μ X) :=
  continuous_of_dominated (F := fun t x => Real.arctan (t + X x)) (bound := fun _ => Real.pi / 2) (fun t => aes_arctan hX t)
    (fun _ => Eventually.of_forall fun _ => arctan_bd _) (integrable_const _)
    (Eventually.of_forall fun _ => Real.continuous_arctan.comp (continuous_id.add continuous_const))

theorem bal_top [IsFiniteMeasure μ] (hX : AEStronglyMeasurable X μ) :
    Tendsto (bal μ X) atTop (𝓝 (∫ _, Real.pi / 2 ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi / 2) (Eventually.of_forall fun t => aes_arctan hX t)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => arctan_bd _) (integrable_const _)
    (Eventually.of_forall fun x => (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_atTop_add_const_right _ (X x) tendsto_id))

theorem bal_bot [IsFiniteMeasure μ] (hX : AEStronglyMeasurable X μ) :
    Tendsto (bal μ X) atBot (𝓝 (∫ _, -(Real.pi / 2) ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi / 2) (Eventually.of_forall fun t => aes_arctan hX t)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => arctan_bd _) (integrable_const _)
    (Eventually.of_forall fun x => (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_atBot_add_const_right _ (X x) tendsto_id))

theorem bal_exists [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hX : AEStronglyMeasurable X μ) : ∃ t, bal μ X t = 0 := by
  have hm : 0 < μ.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top _ _)
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) < ∫ _, Real.pi / 2 ∂μ := by rw [integral_const, smul_eq_mul]; positivity
  have h2 : ∫ _, -(Real.pi / 2) ∂μ < (0 : ℝ) := by
    rw [integral_const, smul_eq_mul]; have : 0 < μ.real univ * (Real.pi / 2) := by positivity
    linarith
  obtain ⟨b, hb⟩ := ((bal_top hX).eventually_const_lt h1).exists
  obtain ⟨a, ha⟩ := ((bal_bot hX).eventually_lt_const h2).exists
  exact mem_range_of_exists_le_of_exists_ge (bal_continuous hX) ⟨a, ha.le⟩ ⟨b, hb.le⟩

theorem bal_cen [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hX : AEStronglyMeasurable X μ) : bal μ X (cen μ X) = 0 := by
  have h : {t | bal μ X t = 0}.Nonempty := bal_exists hμ hX
  unfold cen some'; rw [dite_eq_left h]; exact h.some_mem

theorem cen_eq [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hX : AEStronglyMeasurable X μ) {t : ℝ} (h : bal μ X t = 0) : cen μ X = t :=
  (bal_strictMono hμ hX).injective ((bal_cen hμ hX).trans h.symm)

theorem lt_cen [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hX : AEStronglyMeasurable X μ) {t : ℝ} : t < cen μ X ↔ bal μ X t < 0 := by
  rw [← (bal_strictMono hμ hX).lt_iff_lt, bal_cen hμ hX]

theorem cen_congr {Y : α → ℝ} (h : X =ᵐ[μ] Y) : cen μ X = cen μ Y := by
  have : bal μ X = bal μ Y := by
    funext t; exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  unfold cen; rw [this]

theorem bal_smul (c : ENNReal) (t : ℝ) : bal (c • μ) X t = c.toReal * bal μ X t := by
  unfold bal; rw [integral_smul_measure, smul_eq_mul]

theorem cen_smul {c : ENNReal} (h0 : c ≠ 0) (h1 : c ≠ ⊤) : cen (c • μ) X = cen μ X := by
  have h : ∀ t, bal (c • μ) X t = 0 ↔ bal μ X t = 0 := fun t => by
    rw [bal_smul, mul_eq_zero, or_iff_right (ENNReal.toReal_ne_zero.2 ⟨h0, h1⟩)]
  unfold cen; congr 1; ext t; simp only [mem_ofPred_eq, h]

theorem cen_map {β : Type*} [MeasurableSpace β] {f : α → β} (hf : AEMeasurable f μ) {Y : β → ℝ}
    (hY : AEStronglyMeasurable Y (μ.map f)) : cen (μ.map f) Y = cen μ fun x => Y (f x) := by
  have h : ∀ t, bal (μ.map f) Y t = bal μ (fun x => Y (f x)) t := fun t => by
    unfold bal; exact integral_map hf (aes_arctan hY t)
  unfold cen; congr 1; ext t; simp only [mem_ofPred_eq, h]

/-- The centre moves with a translation. -/
theorem cen_add [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hX : AEStronglyMeasurable X μ) (c : ℝ) :
    cen μ (fun x => X x + c) = cen μ X - c := by
  refine cen_eq hμ (hX.add_const c) ?_
  have := bal_cen hμ hX
  unfold bal at this ⊢
  rw [← this]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; congr 1; ring

/-- **Continuity of the centre.** -/
theorem cen_tendsto {ι : Type*} {l : Filter ι} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {μn : ∀ i, Measure (β i)}
    {Xn : ∀ i, β i → ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hX : AEStronglyMeasurable X μ) (hfin : ∀ᶠ i in l, IsFiniteMeasure (μn i))
    (hn : ∀ᶠ i in l, μn i ≠ 0) (hXn : ∀ᶠ i in l, AEStronglyMeasurable (Xn i) (μn i))
    (h : ∀ t, Tendsto (fun i => bal (μn i) (Xn i) t) l (𝓝 (bal μ X t))) :
    Tendsto (fun i => cen (μn i) (Xn i)) l (𝓝 (cen μ X)) := by
  have hs := bal_strictMono hμ hX
  have h0 := bal_cen hμ hX
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : bal μ X a < 0 := (hs ha).trans_eq h0
    filter_upwards [(h a).eventually_lt_const h1, hfin, hn, hXn] with i h2 h3 h4 h5
    exact (lt_cen h4 h5).2 h2
  · have h1 : 0 < bal μ X a := h0.symm.trans_lt (hs ha)
    filter_upwards [(h a).eventually_const_lt h1, hfin, hn, hXn] with i h2 h3 h4 h5
    rw [← (bal_strictMono h4 h5).lt_iff_lt, bal_cen h4 h5]; exact h2

end CriticalFK.P104
