import CriticalFK.P209Coup
import CriticalFK.P209Swap

/-! P209: the disintegration of the pairs of a wall and its parent. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- **A conditional mean.** -/
theorem cond_id {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] {m : Measure X} [IsFiniteMeasure m] {q : X → Y} (hq : AEMeasurable q m) {h : X → Z}
    (hh : AEMeasurable h m) {c : Y × Z → ℂ} (hc : Measurable c) (hc1 : ∀ p, ‖c p‖ ≤ 1) {F : Y → ℂ} (hF : Measurable F)
    (hF1 : ∀ y, ‖F y‖ ≤ 1) {S : Set Y} (hS : MeasurableSet S)
    (H : ∀ B, MeasurableSet B → ∫ x in q ⁻¹' (B ∩ S), c (q x, h x) ∂m = ∫ x in q ⁻¹' (B ∩ S), F (q x) ∂m) :
    ∀ᵐ y ∂m.map q, y ∈ S → ∫ z, c (y, z) ∂condDistrib h q m y = F y := by
  refine (ae_restrict_iff' hS).1 ?_
  have hj := compProd_map_condDistrib hq hh
  have hfm : StronglyMeasurable fun y => ∫ z, c (y, z) ∂condDistrib h q m y :=
    hc.stronglyMeasurable.integral_kernel_prod_right' (κ := condDistrib h q m)
  have hi : Integrable c (m.map q ⊗ₘ condDistrib h q m) := Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ hc1)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ?_ ?_ fun B hB _ => ?_
  · refine Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => hc1 _)).trans ?_
    simp
  · exact Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hF1)
  · have hBS := hB.inter hS
    rw [Measure.restrict_restrict hB]
    have h1 := Measure.setIntegral_compProd hBS MeasurableSet.univ hi.integrableOn
    simp only [Measure.restrict_univ] at h1
    rw [← h1, hj, setIntegral_map (hBS.prod MeasurableSet.univ) hc.aestronglyMeasurable (hq.prodMk hh),
      setIntegral_map hBS hF.aestronglyMeasurable hq]
    have e : (fun a => (q a, h a)) ⁻¹' ((B ∩ S) ×ˢ univ) = q ⁻¹' (B ∩ S) := by ext x; simp
    rw [e]; exact H B hB

theorem meas_trace_eq {X : Type} [MeasurableSpace X] {A B : X → Layer} (hA : Measurable A) (hB : Measurable B) :
    MeasurableSet {x | (A x).trace = (B x).trace} := by
  have key : ∀ C D : Layer, (∀ n, (C.trace ∩ (P201.bl n : Set ℂ)).Nonempty → (D.trace ∩ (P201.bl n : Set ℂ)).Nonempty) →
      C.trace ⊆ D.trace := by
    intro C D h z hz
    by_contra hzD
    obtain ⟨n, h1, h2⟩ := P201.exists_bl (O := D.traceᶜ) D.closed.isClosed.isOpen_compl hzD
    obtain ⟨w, hw, hw'⟩ := h n ⟨z, hz, h1⟩
    exact h2 hw' hw
  have e : {x | (A x).trace = (B x).trace} = ⋂ n, (({x | ((A x).trace ∩ (P201.bl n : Set ℂ)).Nonempty} ∩
      {x | ((B x).trace ∩ (P201.bl n : Set ℂ)).Nonempty}) ∪ ({x | ((A x).trace ∩ (P201.bl n : Set ℂ)).Nonempty}ᶜ ∩
      {x | ((B x).trace ∩ (P201.bl n : Set ℂ)).Nonempty}ᶜ)) := by
    ext x
    simp only [mem_iInter]
    constructor
    · intro h n
      have h' : (B x).trace = (A x).trace := Eq.symm h
      by_cases h1 : ((A x).trace ∩ (P201.bl n : Set ℂ)).Nonempty
      · refine Or.inl ⟨h1, ?_⟩
        show ((B x).trace ∩ (P201.bl n : Set ℂ)).Nonempty
        rw [h']; exact h1
      · refine Or.inr ⟨h1, ?_⟩
        show ¬ ((B x).trace ∩ (P201.bl n : Set ℂ)).Nonempty
        rw [h']; exact h1
    · intro h
      refine Subset.antisymm (key _ _ fun n hn => ?_) (key _ _ fun n hn => ?_)
      · exact (h n).elim (fun h1 => h1.2) fun h1 => absurd hn h1.1
      · exact (h n).elim (fun h1 => h1.1) fun h1 => absurd hn h1.2
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  have h1 : MeasurableSet {x | ((A x).trace ∩ (P201.bl n : Set ℂ)).Nonempty} := hA (measurable_layer_hit (P201.bl n).isOpen)
  have h2 : MeasurableSet {x | ((B x).trace ∩ (P201.bl n : Set ℂ)).Nonempty} := hB (measurable_layer_hit (P201.bl n).isOpen)
  exact (h1.inter h2).union (h1.compl.inter h2.compl)

/-- The asymmetric set at a wall. -/
def asyW (s : Side) (σ : ℝ) (p : Wall × PlaneField) : Layer := asy (sw s p.1) (p.1.datum s) σ (restrictField (sw s p.1) p.2)

theorem measurable_asyW (ha : U6_1a) (s : Side) (σ : ℝ) : Measurable (asyW s σ) := by
  have h := ha.1.2 ⊤
  have h1 : Measurable fun p : Wall × PlaneField =>
      (sw s p.1, p.1.datum s, (2 - σ) * heightGap, (2 + σ) * heightGap, p.2) :=
    ((measurable_sw s).comp measurable_fst).prodMk (((measurable_datum s).comp measurable_fst).prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
  have h2 := h.comp h1
  have e : asyW s σ = (fun x : Window × ℝ × ℝ × ℝ × Fld ⊤ => if x.1 ≤ ⊤ then
      twoValuedFamily x.1 x.2.1 x.2.2.1 x.2.2.2.1 (restrictField x.1 x.2.2.2.2) else emptyLayer) ∘
      fun p : Wall × PlaneField => (sw s p.1, p.1.datum s, (2 - σ) * heightGap, (2 + σ) * heightGap, p.2) := by
    funext p
    exact (ite_eq_left (show sw s p.1 ≤ ⊤ from le_top)).symm
  rw [e]; exact h2

/-- The height of the parent seen from the wall. -/
def cc (θ : Prm) : ℝ := sideHeight (integerHeight θ.l) θ.t + θ.κ

/-- What is to be proved for a wall, its field and its cut layer. -/
def Fin' (θ : Prm) (p : (Wall × Layer) × PlaneField) : Prop := ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧
  cc θ = p.1.1.datum θ.s + σ * heightGap ∧ p.1.2.trace = (asyW θ.s σ (p.1.1, p.2)).trace

theorem measurableSet_fin (ha : U6_1a) (θ : Prm) : MeasurableSet {p | Fin' θ p} := by
  have h1 : ∀ σ : ℝ, MeasurableSet {p : (Wall × Layer) × PlaneField | cc θ = p.1.1.datum θ.s + σ * heightGap ∧
      p.1.2.trace = (asyW θ.s σ (p.1.1, p.2)).trace} := by
    intro σ
    have m1 : Measurable fun p : (Wall × Layer) × PlaneField => p.1.1 := measurable_fst.comp measurable_fst
    exact (measurableSet_eq_fun measurable_const (((measurable_datum θ.s).comp m1).add_const _)).inter
      (meas_trace_eq (measurable_snd.comp measurable_fst) ((measurable_asyW ha θ.s σ).comp (m1.prodMk measurable_snd)))
  have e : {p | Fin' θ p} = {p : (Wall × Layer) × PlaneField | cc θ = p.1.1.datum θ.s + (-1) * heightGap ∧
      p.1.2.trace = (asyW θ.s (-1) (p.1.1, p.2)).trace} ∪ {p : (Wall × Layer) × PlaneField |
      cc θ = p.1.1.datum θ.s + 1 * heightGap ∧ p.1.2.trace = (asyW θ.s 1 (p.1.1, p.2)).trace} := by
    ext p
    constructor
    · rintro ⟨σ, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨-1, Or.inl rfl, h⟩
      · exact ⟨1, Or.inr rfl, h⟩
  rw [e]; exact (h1 _).union (h1 _)

/-- The parent height is an odd distance away. -/
theorem cc_odd {J : AuxiliaryField} (hJ : Nice J) {θ : Prm} {n m : ℕ} (h : Rl θ J n m) :
    ∃ j : ℤ, cc θ = (canon (wl false (J, n))).datum θ.s + (2 * j + 1) * heightGap := by
  obtain ⟨j, hj⟩ := (gap_spec hJ h.occF h.occT).1
  rw [h.gap] at hj
  have h1 : ((wl false (J, n)).level) % 2 = 1 := ((hJ.valid false).1 _ h.occF).2.1
  have h2 : ((wl true (J, m)).level) % 2 = 0 := ((hJ.valid true).1 _ h.occT).2.1
  rw [h.level] at h2
  have e : (canon (wl false (J, n))).datum θ.s = (wl false (J, n)).datum θ.s := rfl
  rw [e]
  unfold cc Wall.datum sideHeight integerHeight
  rw [hj]
  unfold commonPeriod
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (wl false (J, n)).level = 2 * a + 1 := ⟨(wl false (J, n)).level / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, θ.l = 2 * b := ⟨θ.l / 2, by omega⟩
  rw [ha, hb]
  cases θ.s <;> cases θ.t <;> simp only [Side.sign]
  · exact ⟨b - a + 2 * j - 1, by push_cast; ring⟩
  · exact ⟨b - a + 2 * j, by push_cast; ring⟩
  · exact ⟨b - a + 2 * j - 2, by push_cast; ring⟩
  · exact ⟨b - a + 2 * j - 1, by push_cast; ring⟩

end CriticalFK.P209
