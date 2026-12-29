import CriticalFK.P653Plan
import CriticalFK.P907Limit
import CriticalFK.P908Read

/-! P1273: Gap5 of P653. The path at a node, given the paths above it, is a corner path from a uniform target in the current window. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1273
open S48 S07 P653

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- A history, filled up by a constant path. -/
def fill (a : List ℕ) (h : History a) (b : List ℕ) : CornerPath :=
  if hb : b <+: a ∧ b ≠ a then h ⟨b, hb⟩ else S08.emptyCorner

theorem fill_measurable (a : List ℕ) : Measurable (fill a) := by
  refine Measurable.of_eval fun b => ?_
  by_cases hb : b <+: a ∧ b ≠ a
  · simp only [fill, hb, ne_eq, not_false_eq_true, and_self, dite_true]; exact measurable_pi_apply _
  · simp only [fill, hb, dite_false]; exact measurable_const

/-- The target as a function of history and numbers. -/
def goal (s : Option (ℝ × ℝ)) (a : List ℕ) (q : History a × P660.Marks) : ℝ :=
  P910.aimM (P908.rimM (fill a q.1) [] (P908.toCoord (startRim s)) a, q.2)

theorem goal_measurable (s : Option (ℝ × ℝ)) (a : List ℕ) : Measurable (goal s a) :=
  P910.aimM_measurable.comp
    (((P908.measurable_rimM a []).comp (measurable_const.prodMk ((fill_measurable a).comp measurable_fst))).prodMk measurable_snd)

theorem history_measurable (h : IsFan Φ) (a : List ℕ) : Measurable (history Φ a) :=
  Measurable.of_eval fun b => h.1.2.2.1.comp (h.2.2.2.2.1 b.1)

theorem goal_ae (h : IsFan Φ) (a : List ℕ) :
    ∀ᵐ z ∂Φ.law, P910.aim T (Φ.node z a) = goal Φ.start a (history Φ a z, Φ.marks z) := by
  filter_upwards [P910.aim_ae h a, P908.paths_ae h] with z h1 h2
  rw [h1]
  have e : P908.rimM (fill a (history Φ a z)) [] (P908.toCoord (startRim Φ.start)) a = P908.toCoord (Φ.rim z a) := by
    refine (P908.rimM_congr a [] _ fun c hc hc' => ?_).trans (P908.rimM_eq (p := Φ.path z) h2 a [] _)
    simp only [List.nil_append, fill, hc, hc', ne_eq, not_false_eq_true, and_self, dite_true]
    rfl
  unfold goal
  rw [e]
  rfl

/-- The corner law from a target. -/
def corner : Kernel ℝ CornerPath where
  toFun t := cornerLaw (t, 1 - t)
  measurable' := (P165.measurable_cornerLaw P149.L5_1_of).comp (measurable_id.prodMk (measurable_const.sub measurable_id))

theorem corner_apply (t : ℝ) : corner t = cornerLaw (t, 1 - t) := rfl

instance : IsFiniteKernel corner := ⟨⟨1, ENNReal.one_lt_top, fun _ => P165.cornerLaw_mass P149.L5_1_of _⟩⟩

/-- What holds for almost every time holds at the target. -/
theorem aim_all (h : IsFan Φ) (a : List ℕ) {P : ℝ → Prop} (hP : ∀ᵐ t ∂P910.unitTime, P t) :
    ∀ᵐ z ∂Φ.law, P (P910.aim T (Φ.node z a)) := by
  filter_upwards [ae_of_ae_map (P910.st_aemeasurable h a) (P910.aimed h a hP), P910.aim_ae h a] with z h1 h2
  rw [h2]; exact h1

/-- The redraw of a path at a node, tested with the history. -/
theorem box_law (hD : DiskLaw) (h : IsFan Φ) (a : List ℕ) {A : Set (History a)} {E : Set CornerPath}
    (hA : MeasurableSet A) (hE : MeasurableSet E) :
    Φ.law (history Φ a ⁻¹' A ∩ (fun z => Φ.path z a) ⁻¹' E) =
      ∫⁻ z in history Φ a ⁻¹' A, corner (P910.aim T (Φ.node z a)) E ∂Φ.law := by
  have hT := h.1
  have := P910.unit_prob hT
  have := h.2.2.2.1
  obtain ⟨κ, hκ, hlaw⟩ := h.2.2.2.2.2.2.2.2.2
  have := hκ.1
  have hB : MeasurableSet (T.path ⁻¹' E) := hT.2.2.1 hE
  have hh := history_measurable h a
  have hhm : Measurable fun z => (history Φ a z, Φ.marks z) := hh.prodMk h.2.2.2.2.2.1
  have hlt (b : Ancestor a) : b.1.length < a.length :=
    lt_of_le_of_ne b.2.1.length_le fun e => b.2.2 (b.2.1.eq_of_length e)
  let g : P910.Below Ω a.length → History a := fun p b => T.path (p.1 ⟨b.1, hlt b⟩)
  have hg : Measurable g := Measurable.of_eval fun b => hT.2.2.1.comp ((measurable_pi_apply _).comp measurable_fst)
  have h1 := hlaw a.length {a} (g ⁻¹' A) (fun _ => T.path ⁻¹' E) (by simp) (hg hA) fun _ => hB
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h1
  let G : (History a × P660.Marks) × LoopDisk → ℝ≥0∞ := fun p =>
    (Prod.fst ⁻¹' A : Set (History a × P660.Marks)).indicator (fun q => κ (p.2, goal Φ.start a q) (T.path ⁻¹' E)) p.1
  have hG : Measurable G := by
    have h2 : Measurable fun p : (History a × P660.Marks) × LoopDisk => κ (p.2, goal Φ.start a p.1) (T.path ⁻¹' E) :=
      (κ.measurable_coe hB).comp (measurable_snd.prodMk ((goal_measurable _ a).comp measurable_fst))
    exact h2.indicator ((measurable_fst.comp measurable_fst) hA)
  have hd : Measurable fun z => T.disk (Φ.node z a) := hT.2.1.comp (h.2.2.2.2.1 a)
  have hav := P910.avg_measurable (κ := κ) hT hB
  have h3 : ∫⁻ z in history Φ a ⁻¹' A, κ (ask T (Φ.node z a)) (T.path ⁻¹' E) ∂Φ.law =
      ∫⁻ z, G ((history Φ a z, Φ.marks z), T.disk (Φ.node z a)) ∂Φ.law := by
    rw [← lintegral_indicator (hh hA)]
    refine lintegral_congr_ae ?_
    filter_upwards [goal_ae h a] with z hz
    simp only [G, indicator, mem_preimage]
    rw [← hz]; rfl
  have h4 : ∫⁻ z, G ((history Φ a z, Φ.marks z), T.disk (Φ.node z a)) ∂Φ.law =
      ∫⁻ z, ∫⁻ y, G ((history Φ a z, Φ.marks z), y) ∂unitLaw ∂Φ.law := by
    rw [← lintegral_map hG (hhm.prodMk hd), hD Ω Z T Φ h a, lintegral_prod _ hG.aemeasurable,
      lintegral_map hG.lintegral_prod_right' hhm]
  refine h1.trans (h3.trans (h4.trans ?_))
  rw [← lintegral_indicator (hh hA)]
  have hc : ∀ᵐ t ∂P910.unitTime, P910.avg κ (T.path ⁻¹' E) t = corner t E := by
    filter_upwards [P907.avg_corner hT h.2.1 hκ hE, ae_restrict_mem measurableSet_Ioo] with t ht ht'
    rw [ht, P163.positiveCorner_eq (show P907.begin t ∈ F04.positiveQuadrant from ⟨ht'.1, sub_pos.2 ht'.2⟩)]
    rfl
  refine lintegral_congr_ae ?_
  filter_upwards [goal_ae h a, aim_all h a hc] with z hz hz'
  by_cases hm : history Φ a z ∈ A
  · simp only [G, indicator, mem_preimage, hm, ite_true]
    rw [← hz', hz]; rfl
  · simp only [G, indicator, mem_preimage, hm, ite_false, lintegral_zero]

/-- The joint law of history and path. -/
theorem joint_law (hD : DiskLaw) (h : IsFan Φ) (a : List ℕ) {F : History a × CornerPath → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (history Φ a z, Φ.path z a) ∂Φ.law =
      ∫⁻ z, ∫⁻ v, F (history Φ a z, v) ∂corner (P910.aim T (Φ.node z a)) ∂Φ.law := by
  have := h.2.2.2.1
  have hh := history_measurable h a
  have hp : Measurable fun z => Φ.path z a := h.1.2.2.1.comp (h.2.2.2.2.1 a)
  let κ : Kernel Z CornerPath := corner.comap (fun z => P910.aim T (Φ.node z a)) ((P910.aim_measurable h.1).comp (h.2.2.2.2.1 a))
  have hf : Measurable fun p : Z × CornerPath => (history Φ a p.1, p.2) := (hh.comp measurable_fst).prodMk measurable_snd
  have e : Φ.law.map (fun z => (history Φ a z, Φ.path z a)) = (Φ.law.compProd κ).map fun p => (history Φ a p.1, p.2) := by
    refine Measure.ext_prod fun {A E} hA hE => ?_
    have e1 : (fun p : Z × CornerPath => (history Φ a p.1, p.2)) ⁻¹' (A ×ˢ E) = (history Φ a ⁻¹' A) ×ˢ E := rfl
    rw [Measure.map_apply (hh.prodMk hp) (hA.prod hE), Measure.map_apply hf (hA.prod hE), e1,
      Measure.compProd_apply_prod (hh hA) hE]
    exact box_law hD h a hA hE
  rw [← lintegral_map hF (hh.prodMk hp), e, lintegral_map hF hf]
  refine (Measure.lintegral_compProd (hF.comp hf)).trans ?_
  rfl

theorem Gap5_of : CriticalFK.P653.Gap5 := by
  intro _ hD hW Ω Z _ _ T Φ h a
  obtain ⟨h1, h2⟩ := hW Ω Z T Φ h a
  refine ⟨h1, fun F hF => ?_⟩
  rw [joint_law hD h a hF]
  have hm : Measurable fun p : History a × ℝ => ∫⁻ v, F (p.1, v) ∂corner p.2 := by
    have : Measurable fun q : (History a × ℝ) × CornerPath => F (q.1.1, q.2) :=
      hF.comp (measurable_fst.fst.prodMk measurable_snd)
    exact this.lintegral_kernel_prod_right' (κ := corner.comap Prod.snd measurable_snd)
  exact h2 _ hm

end CriticalFK.P1273
#print axioms CriticalFK.P1273.Gap5_of
