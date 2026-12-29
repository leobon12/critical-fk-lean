import CriticalFK.P1854Tree
import CriticalFK.P534Unit

/-! P1906: the tree of a pair of area one is a random variable (after `P1854.tree_meas`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S48 P1637 P655 P912 P1854

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem tree_unit {μ : Measure (Core Z)} (hμ : P534.UnitCore Φ μ) (h : IsFan Φ) : AEMeasurable (coreTree Φ) μ := by
  have pr : IsProbabilityMeasure Φ.law := h.2.2.2.1
  refine aemeasurable_pi_iff.2 fun A => measurable_inr.comp_aemeasurable (f := fun q => P661.treeLim Φ q A) ?_
  let s := (P661.sideOf A).1
  let a := (P661.sideOf A).2
  have lift : ∀ {N : Type} [MeasurableSpace N] {f : Z → N}, AEMeasurable f Φ.law → AEMeasurable (fun q : Core Z => f (q.2.2 s)) μ :=
    fun hf => hf.comp_quasiMeasurePreserving ((Measure.quasiMeasurePreserving_snd (μ := mixedLength) (ν := Φ.law)).comp
      ⟨P534.UnitCore.side_measurable s, hμ.side s⟩)
  have hr : Measurable fun q : Core Z => q.2.1 := measurable_snd.fst
  have hL : AEMeasurable (fun q : Core Z => q.2.1 * Φ.size (q.2.2 s) a) μ := hr.aemeasurable.mul (lift (size_aemeasurable h a []))
  have hP : AEMeasurable (fun q : Core Z => Φ.path (q.2.2 s) a) μ := lift (measurable_path h a).aemeasurable
  have hA : AEMeasurable (fun q : Core Z => (T.disk (Φ.node (q.2.2 s) a)).totalArea) μ :=
    lift (P484.measurable_totalArea.comp (h.1.2.1.comp (h.2.2.2.2.1 a))).aemeasurable
  have hf : AEMeasurable (fun z => decide (Φ.Fresh z a)) Φ.law := ae_of_null fun b => null_decide (null_fresh h a) b
  have hsrc : AEMeasurable (fun z => if Φ.Fresh z a then Φ.marks z a 0 else 0) Φ.law := by
    have hg : Measurable fun p : Bool × ℝ => if p.1 then p.2 else 0 := Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd measurable_const
    refine (hg.comp_aemeasurable (hf.prodMk (marks_measurable h a 0).aemeasurable)).congr (ae_of_all _ fun z => ?_)
    show (if decide (Φ.Fresh z a) = true then _ else _) = _
    by_cases hz : Φ.Fresh z a <;> simp [hz]
  have hd : AEMeasurable (fun q : Core Z => P661.dirOf Φ q.1 (q.2.2 s) a) μ := by
    unfold P661.dirOf
    by_cases ha : a = []
    · simp only [ha, ite_true]; exact measurable_fst.aemeasurable
    · simp only [ha, ite_false]; exact lift (ae_of_null fun b => null_rightward h a b)
  have hlab : ∀ j, AEMeasurable (fun z => (P661.slotOf Φ z a j).getD 1) Φ.law := fun j => by
    simp only [slot_code]; exact label_code.comp_aemeasurable (slot_meas h a j)
  have hord : ∀ i j, AEMeasurable (fun z => P661.orderOf (P661.slotOf Φ z a i) (P661.slotOf Φ z a j)) Φ.law := fun i j => by
    simp only [slot_code]; exact order_code.comp_aemeasurable ((slot_meas h a i).prodMk (slot_meas h a j))
  have hlife : AEMeasurable (fun q : Core Z => ENNReal.ofReal (q.2.1 * Φ.size (q.2.2 s) a * (Φ.path (q.2.2 s) a).1.toReal)) μ :=
    (hL.mul (measurable_fst.ennreal_toReal.comp_aemeasurable hP)).ennreal_ofReal
  exact aemeasurable_const.prodMk ((lift (ae_of_null fun b => null_positive h a b)).prodMk (hd.prodMk ((lift hsrc).prodMk (hlife.prodMk
    ((((hL.pow_const 2).mul hA).ennreal_ofReal).prodMk ((P1645.limPath_measurable.comp_aemeasurable (hP.prodMk hL)).prodMk
      ((aemeasurable_pi_iff.2 fun j => measurable_inr.comp_aemeasurable (lift (hlab j))).prodMk
        (aemeasurable_pi_iff.2 fun j => measurable_inr.comp_aemeasurable (lift (hord j.unpair.1 j.unpair.2))))))))))

end CriticalFK.P1906
#print axioms CriticalFK.P1906.tree_unit
