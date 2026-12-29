import CriticalFK.P495Record
import CriticalFK.P495CountingSelection

/-! P495: a single Borel intrinsic length reads every loop of almost every cut record. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S08 S09 ST3

theorem palm_all_loops {P : Measure ST2.State} {ν : Measure LoopCollection}
    {G : ST2.State × Loop → Prop}
    (h : ∀ᵐ x ∂decoratedLoopPalm P ν, G (x.1, x.2.2.1)) :
    ∀ᵐ x ∂decoratedLoopPalm P ν, ∀ i : Occurrence x.2.1, G (x.1, occurrenceLoop i) := by
  have hbase : ∀ᵐ x ∂P.prod ν, ∀ i : Occurrence x.2, G (x.1, occurrenceLoop i) := by
    filter_upwards [Measure.ae_ae_of_ae_bind P170.decorated_measurable.aemeasurable h] with x hx
    have hm : Measurable (fun y : Loop × Bool => (x.1, x.2, y.1, y.2)) := by fun_prop
    have hb := Measure.ae_ae_of_ae_prod (ae_of_ae_map hm.aemeasurable hx)
    apply (P189.ae_counting (p := fun l => G (x.1, l))).1
    filter_upwards [hb] with l hl
    obtain ⟨b, hb⟩ := hl.exists
    exact hb
  obtain ⟨N, hN, hmN, hzN⟩ := exists_measurable_superset_of_null (ae_iff.1 hbase)
  let f : DecoratedPalmPoint → ST2.State × LoopCollection := fun x => (x.1, x.2.1)
  have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
  apply P189.ae_bind P170.decorated_measurable.aemeasurable (N := f ⁻¹' N) (hf hmN)
  · intro x hx
    by_contra hn
    exact hx (hN hn)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzN] with x hx
    rw [Measure.map_apply (by fun_prop) (hf hmN)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun y hy => hx hy)

theorem record_sigmaFinite {J : Measure CutRecord}
    (j₂ : J.map recordPair = decoratedPairLaw (quantumPairLaw 2 criticalPalmConstant)
      (nestedDiskLaw 1 zero_lt_one : Measure LoopCollection)) : SigmaFinite J := by
  have := (P189.pair_facts P192.intrinsic_version_closed).1
  apply SigmaFinite.of_map _ measurable_recordPair.aemeasurable
  rw [j₂]
  unfold decoratedPairLaw
  infer_instance

theorem record_central_borel_length {J : Measure CutRecord} [SFinite J]
    (h : ∀ᵐ r ∂J, intrinsicLength r.1.1 r.1.2.2.1 = r.2.1.1.1 ∧ 0 < r.2.1.1.1) :
    ∃ L : ST2.State × Loop → ℝ, Measurable L ∧
      ∀ᵐ q ∂J.map (fun r : CutRecord => P189.forget r.1),
        intrinsicLength q.1 q.2 = L q ∧ 0 < intrinsicLength q.1 q.2 := by
  have := P189.record_standard
  have := P189.state_standard
  have : PolishSpace Loop := loop_polish
  exact P189.borel_version J
    (g := fun r : CutRecord => P189.forget r.1) (P189.measurable_forget.comp measurable_fst)
    (m := fun r : CutRecord => r.2.1.1.1) (by fun_prop)
    (F := fun q : ST2.State × Loop => intrinsicLength q.1 q.2) h

theorem record_borel_lengths {J : Measure CutRecord}
    (j₁ : J.map Prod.fst = criticalDecoratedPalm)
    (j₂ : J.map recordPair = decoratedPairLaw (quantumPairLaw 2 criticalPalmConstant)
      (nestedDiskLaw 1 zero_lt_one : Measure LoopCollection))
    (hv : ∀ᵐ r ∂J, r.Valid 2) :
    ∃ L : ST2.State × Loop → ℝ, Measurable L ∧
      ∀ᵐ r ∂J, ∀ i : Occurrence r.1.2.1,
        L (r.1.1, occurrenceLoop i) = intrinsicLength r.1.1 (occurrenceLoop i) := by
  have := record_sigmaFinite j₂
  obtain ⟨L, hm, hL⟩ := record_central_borel_length (J := J) (by
    filter_upwards [record_length j₂ hv, hv] with r hr hvr
    exact ⟨hr, hvr.1.1⟩)
  have he : J.map (fun r : CutRecord => P189.forget r.1) = criticalDecoratedPalm.map P189.forget := by
    rw [← j₁, Measure.map_map P189.measurable_forget measurable_fst]
    rfl
  rw [he] at hL
  have hcentral : ∀ᵐ q ∂criticalDecoratedPalm,
      intrinsicLength q.1 q.2.2.1 = L (q.1, q.2.2.1) :=
    (ae_of_ae_map P189.measurable_forget.aemeasurable hL).mono (fun _ h => h.1)
  have hall : ∀ᵐ q ∂criticalDecoratedPalm, ∀ i : Occurrence q.2.1,
      intrinsicLength q.1 (occurrenceLoop i) = L (q.1, occurrenceLoop i) :=
    palm_all_loops (G := fun q => intrinsicLength q.1 q.2 = L q) hcentral
  refine ⟨L, hm, ?_⟩
  have hr : ∀ᵐ r ∂J, ∀ i : Occurrence r.1.2.1,
      intrinsicLength r.1.1 (occurrenceLoop i) = L (r.1.1, occurrenceLoop i) :=
    ae_of_ae_map (p := fun q : DecoratedPalmPoint => ∀ i : Occurrence q.2.1,
      intrinsicLength q.1 (occurrenceLoop i) = L (q.1, occurrenceLoop i))
      measurable_fst.aemeasurable (by rw [j₁]; exact hall)
  exact hr.mono fun _ h i => (h i).symm

#print axioms record_borel_lengths
end CriticalFK.P495
