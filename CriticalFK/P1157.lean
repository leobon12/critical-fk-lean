import CriticalFK.P594Plan
import CriticalFK.P1302Borel
import CriticalFK.P505Readout
import CriticalFK.P656Boundary

/-! P1157: holes, outside readings and the joint block readings are Borel on the raw sample
(gap 1 of the plan of P594), from the two named Borel statements for blocks and cuts. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1157
open I01 P564 P594

/-- A reader of the map and of two callers, one of the tree and one of the mosaic, is Borel. -/
theorem two_callers {B : Type} [MeasurableSpace B] (a b : S12.Address)
    (g : (k : ℕ) → (M : ST1.F (ST4.size k)) → Option (FanCaller (ST1.representative M)) →
      Option (FanCaller (ST1.representative M)) → B) :
    Measurable fun x : PalmSample => g x.1 x.2.1.1.1 (finiteCaller x a) (mosaicCaller x b) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      g k q.1 (finiteCaller (tapeAt q.1 t (ST1.cornerMarks _,q.2)) a)
        (mosaicCaller (tapeAt q.1 t (ST1.cornerMarks _,q.2)) b) := by
    refine measurable_from_prod_countable_right fun M => ?_
    have h1 : Measurable (β := Option (Cl (corner M))) fun u : Seeds =>
        finiteCaller (tapeAt M t (ST1.cornerMarks _,u)) a :=
      (P505.finiteCaller_measurable (corner M) t a).mono le_rfl le_top
    have h2 : Measurable (β := Option (Cl (corner M))) fun u : Seeds =>
        mosaicCaller (tapeAt M t (ST1.cornerMarks _,u)) b := mosaicCaller_measurable (corner M) t b
    exact (measurable_of_countable (fun o : Option (Cl (corner M)) × Option (Cl (corner M)) =>
      g k M o.1 o.2)).comp (h1.prodMk h2)
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 :=
    P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  exact congrArg₂ (g k x.1.1)
    (P505.finiteCaller_marks x.1.2 (ST1.cornerMarks _) x.2 t a)
    (mosaicCaller_marks (t := t) (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl b)

theorem diskSize_measurable (l : S12.Address) : Measurable (diskSize l) :=
  two_callers l [] fun _ M (o : Option (FanCaller (ST1.representative M))) _ =>
    (o.map fun d : FanCaller (ST1.representative M) => S03.diskVolume d.disk.filling.2).getD 0

theorem diskPerimeter_measurable (l : S12.Address) : Measurable (diskPerimeter l) :=
  two_callers l [] fun _ M (o : Option (FanCaller (ST1.representative M))) _ =>
    (o.map fun d : FanCaller (ST1.representative M) => d.disk.filling.1).getD 0

theorem sphereSize_measurable : Measurable sphereSize :=
  two_callers [] [] fun k _ _ _ => 2 * (k + 1)

theorem tree_measurable (P : ℝ) : Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) :=
  measurable_pi_iff.2 fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a

theorem outTree_measurable (P : ℝ) (l : S12.Address) : Measurable (outTree P l) := by
  refine measurable_pi_iff.2 fun a => ?_
  unfold outTree
  have h1 : Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) a :=
    P505.finitePrimary_measurable P (pairAreaUnit P) a
  have a1 : Measurable fun n : ℕ => (n : ℝ) := measurable_of_countable _
  have h2 : Measurable fun x : PalmSample =>
      ENNReal.ofReal (pairAreaUnit P * ((diskSize a x : ℝ) - diskSize l x)) :=
    (((a1.comp (diskSize_measurable a)).sub (a1.comp (diskSize_measurable l))).const_mul _).ennreal_ofReal
  by_cases h : l <+: a
  · simp only [h, ite_true]
    exact measurable_const
  · by_cases h' : Above a l
    · simp only [h, h', ite_true, ite_false]
      exact continuous_setArea.measurable.comp (h2.prodMk h1)
    · simp only [h, h', ite_false]
      exact h1

end CriticalFK.P1157
