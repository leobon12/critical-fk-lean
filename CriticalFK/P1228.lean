import CriticalFK.P1228Global
import CriticalFK.P1228Fill
import CriticalFK.P909Plan
import CriticalFK.P841
import CriticalFK.P804
import CriticalFK.P955
import CriticalFK.P956

/-! P1228: branching of the finite fan with the rich record (gap 3 of P909). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1228
open I01 S48 P657 P842 P909

/-- Attach fresh tapes to fillings which are independent given the rich record. -/
theorem attach (μ : Measure Rich) :
    ((μ.bind (P800.markedKernel Prod.fst)).prod tapesLaw).map
        (fun p => (p.1.1, zipInputs (p.1.2,p.2))) =
      μ.bind fun q => (Measure.infinitePi fun i => fanLaw (sizeAt q.1 i)).map (Prod.mk q) := by
  have hm1 : Measurable (P800.markedKernel (Prod.fst : Rich → Word)) :=
    P800.markedKernel_measurable measurable_fst
  have hm2 : Measurable fun q : Rich =>
      (Measure.infinitePi fun i => fanLaw (sizeAt q.1 i)).map (Prod.mk q) := by
    have h : Measurable fun p : Rich × Word =>
        (Measure.infinitePi fun i => fanLaw (sizeAt p.2 i)).map (Prod.mk p.1) :=
      measurable_from_prod_countable_left fun W =>
        Measurable.map_prodMk_left (ν := Measure.infinitePi fun i => fanLaw (sizeAt W i))
    exact h.comp (measurable_id.prodMk measurable_fst)
  have hΦ : Measurable fun p : (Rich × (ℕ → S08.Filling)) × Tapes =>
      (p.1.1, zipInputs (p.1.2,p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (zipInputs_measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  ext S hS
  have hg := measurable_measure_prodMk_left (ν := tapesLaw) (hΦ hS)
  rw [Measure.map_apply hΦ hS, Measure.prod_apply (hΦ hS),
    Measure.lintegral_bind hm1.aemeasurable hg.aemeasurable,
    Measure.bind_apply hS hm2.aemeasurable]
  refine lintegral_congr fun q => ?_
  have hq : MeasurableSet (Prod.mk q ⁻¹' S : Set (ℕ → FanInput)) := measurable_prodMk_left hS
  have hz : ((P800.childLaw q.1).prod tapesLaw).map zipInputs =
      Measure.infinitePi fun i => fanLaw (sizeAt q.1 i) :=
    zipInputs_law (q.1.1, q.1.2, 0, fun _ => 0)
  rw [P800.markedKernel, lintegral_map hg measurable_prodMk_left,
    Measure.map_apply measurable_prodMk_left hS,
    ← hz, Measure.map_apply zipInputs_measurable hq,
    Measure.prod_apply (zipInputs_measurable hq)]
  rfl

theorem Gap3_of : CriticalFK.P909.Gap3 := by
  intro k w hfit
  obtain ⟨hk, hv⟩ := hfit
  have hr := P800.rootRecord_measurable w
  have hR := P955.Gap1_of P804.Gap7_of k hk w hv
  obtain ⟨he, hraw, -⟩ := id hR
  have hrf := richFill_measurable w he hr
  have hct : Measurable fun v : FanInput × Tapes => childTapes w v.1 (rawTapes w v) :=
    (P956.childTapes_measurable w he).comp (measurable_fst.prodMk hraw)
  have hj : Measurable fun v : FanInput × Tapes =>
      (richFill w v.1, childTapes w v.1 (rawTapes w v)) := (hrf.comp measurable_fst).prodMk hct
  refine ⟨measurable_fst.comp hrf, measurable_fst.prodMk (zipInputs_measurable.comp
    (((P800.fillings_measurable w).comp measurable_fst).prodMk hct)), ?_⟩
  have hΦ : Measurable fun p : (Rich × (ℕ → S08.Filling)) × Tapes =>
      (p.1.1, zipInputs (p.1.2,p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk (zipInputs_measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h1 := congrArg (Measure.map fun p : (Rich × (ℕ → S08.Filling)) × Tapes =>
    (p.1.1, zipInputs (p.1.2,p.2))) (joint_law w P841.Gap4_of (by omega) hR hr)
  rw [Measure.map_map hΦ hj, fill_law w hk hv] at h1
  exact Eq.trans h1 (attach _)

end CriticalFK.P1228

example : CriticalFK.P909.Gap3 := CriticalFK.P1228.Gap3_of
#print axioms CriticalFK.P1228.Gap3_of
