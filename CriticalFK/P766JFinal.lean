import CriticalFK.P766JRaw

/-! P766: **the two statements for the path of the jumps**, `JTimes` and `JPass`, from the facts collected in `Hyp`; and, almost surely, at almost every
time the raw split of the remaining disk is the value of the path of the jumps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P100 (state)
open F04 (positiveQuadrant)

theorem JTimes_of (H : Hyp) : JTimes :=
  J_times_plan H P852.Gap1_of P853.Gap2_of P854.Gap3_of P855.Gap4_of P856.Gap5_of P857.Gap6_of P858.Gap7_of P859.Gap8_of Raw.Gap9_of

theorem JPass_of (H : Hyp) : JPass :=
  J_pass_plan H P852.Gap1_of P853.Gap2_of P854.Gap3_of P855.Gap4_of P856.Gap5_of P857.Gap6_of P858.Gap7_of P859.Gap8_of Raw.Gap9_of

section Class
variable (H : Hyp) {B : Set ℝ} (C : Cls B) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hn : u ∉ B) {s : ℝ} (hs : 0 < s)
include H C hu hn hs

/-- At a fixed time. -/
theorem raw_fixed (t : ℝ≥0) : ∀ᵐ w ∂sL (s * u, s * (1 - u)), P475.rawSplit 2 w.1 (gE w) t = (Ln w).val t := by
  have hT := C.typ u hu hn s hs
  have hO : StableO (fun _ : LengthPath => (t : ℝ≥0∞)) := fun _ _ _ _ h _ _ => h
  have hU := Raw.times H C hu hn hs (fun _ => (t : ℝ≥0∞)) measurable_const hO
  filter_upwards [H.ae_smp hT, Raw.Gap9_of H B C u hu hn s hs _ measurable_const hO hU] with w S k
  unfold P475.rawSplit
  by_cases h : Survives (ex w) t
  · have h1 := k t rfl h
    have hp := S.good.reg.2.2.2.1 t h
    have h2 : remSplit (pinchRun 2 w.1 (gE w)) t ≠ 0 := by
      rw [show remSplit (pinchRun 2 w.1 (gE w)) t = (Ln w).val t from h1]
      intro e
      change (Ln w).val t ∈ positiveSplits at hp
      rw [e] at hp; exact lt_irrefl _ hp.1
    rw [ite_eq_left (show (t : ℝ≥0∞) < duration 2 w.1 (gE w) from h), ← (Raw.rem_ne (d := w.1) (g := gE w) h h2).2]
    exact h1
  · have h2 := S.good.reg.2.2.2.2.2.1 t (not_lt.1 h)
    rw [ite_eq_right (show ¬ (t : ℝ≥0∞) < duration 2 w.1 (gE w) from h)]
    exact h2.symm

/-- **At almost every time.** -/
theorem raw_most : ∀ᵐ w ∂sL (s * u, s * (1 - u)), ∀ᵐ t : ℝ, 0 < t → (jumpReadout 2 w.1 (gE w)).val t.toNNReal = P475.rawSplit 2 w.1 (gE w) t.toNNReal := by
  have hT := C.typ u hu hn s hs
  have := J_prob hT.pos
  have hfin : IsProbabilityMeasure (sL (s * u, s * (1 - u))) := by show IsProbabilityMeasure ((S05.J 2 _).prod (levelLaw 0)); infer_instance
  obtain ⟨m, -⟩ := H.trans.2.2 _ hT.pos 0
  have hmg : ∀ᵐ w ∂sL (s * u, s * (1 - u)), P112.Marks (m.mk _ w).1 ∧ P106.Gen (m.mk _ w).2 := by
    filter_upwards [H.ae_smp hT, m.ae_eq_mk] with w S e
    rw [← e]; exact ⟨S.raw.marks, S.raw.fin.gen⟩
  obtain ⟨P, hP⟩ := P474.rawSamples_version (sL (s * u, s * (1 - u))) (fun w => (m.mk _ w).1) (fun w => (m.mk _ w).2) m.measurable_mk.fst m.measurable_mk.snd hmg
  obtain ⟨F, hF, hFe⟩ := P.rawSplit_version 2 (sL (s * u, s * (1 - u)))
  have hL := H.aem_ln hT
  have hF' : ∀ᵐ w ∂sL (s * u, s * (1 - u)), ∀ t, F w t = P475.rawSplit 2 w.1 (gE w) t := by
    filter_upwards [m.ae_eq_mk, hP, hFe] with w e1 e2 e3 t
    rw [e3, e2.1, e2.2, ← e1]; rfl
  have hA : MeasurableSet {q : ℝ × (MarkedD × Fld dWin) | (hL.mk _ q.2).val q.1.toNNReal = F q.2 q.1.toNNReal} :=
    measurableSet_eq_fun (P104.measurable_eval (hL.measurable_mk.comp measurable_snd) measurable_fst.real_toNNReal)
      (hF.comp (measurable_snd.prodMk measurable_fst.real_toNNReal))
  have h1 : ∀ᵐ t : ℝ, ∀ᵐ w ∂sL (s * u, s * (1 - u)), (hL.mk _ w).val t.toNNReal = F w t.toNNReal := ae_of_all _ fun t => by
    filter_upwards [raw_fixed H C hu hn hs t.toNNReal, hL.ae_eq_mk, hF'] with w a b c
    rw [c, a, ← b]
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := sL (s * u, s * (1 - u))) hA).1 h1
  filter_upwards [h2, hL.ae_eq_mk, hF'] with w a b c
  filter_upwards [a] with t ht _
  rw [← c, ← ht, ← b]; rfl

end Class

/-- **Almost surely the raw splits are at almost every time the values of the path of the jumps**, for the law of the cuts. -/
theorem raw_cut (H : Hyp) : ForSplits fun z => ∀ᵐ p ∂S44.cutLaw z, ∀ᵐ t : ℝ, 0 < t →
    (jumpReadout 2 p.1 p.2).val t.toNNReal = P475.rawSplit 2 p.1 p.2 t.toNNReal := by
  obtain ⟨B, hB0, C⟩ := H.cls
  intro s hs
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with u hn hu
  have h := P858.ae_cut H (C.typ u hu hn s hs).pos (P := fun p => ∀ᵐ t : ℝ, 0 < t →
    (jumpReadout 2 p.1 p.2).val t.toNNReal = P475.rawSplit 2 p.1 p.2 t.toNNReal) (raw_most H C hu hn hs)
  filter_upwards [h] with p ⟨g₀, a, b⟩
  obtain ⟨d, g⟩ := p
  obtain ⟨a1, a2, a3, a4⟩ := a
  cases g; cases g₀
  simp only at a1 a2 a3 a4
  subst a1 a2 a3 a4
  exact b

end CriticalFK.P766.J

#print axioms CriticalFK.P766.J.JTimes_of
#print axioms CriticalFK.P766.J.JPass_of
#print axioms CriticalFK.P766.J.raw_cut
