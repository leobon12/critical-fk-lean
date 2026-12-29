import CriticalFK.S10StatementsPalm
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N21_2FinModA
import IGBlueprint.Lib.N34_2_Eval

noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint

namespace CriticalFK.P206
open S10

/-- A measurable retract of a standard Borel space is standard Borel. -/
theorem standardBorel_retract {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] {encode : X → Y} {decode : Y → X}
    (he : Measurable encode) (hd : Measurable decode)
    (hi : Function.LeftInverse decode encode) : StandardBorelSpace X := by
  have hr : range encode = {y | encode (decode y) = y} := by
    ext y
    exact ⟨fun ⟨x, h⟩ => by simp only [← h, mem_ofPred_eq, hi x],
      fun h => ⟨decode y, h⟩⟩
  have hm : MeasurableSet (range encode) := by
    rw [hr]
    exact measurableSet_eq_fun (he.comp hd) measurable_id
  have hb := MeasurableEmbedding.of_measurable_inverse he hm hd hi
  have := hm.standardBorel
  exact Lib.N79_1Std.standard_of_equiv hb.equivRange

theorem auxiliary_standardBorel : StandardBorelSpace AuxiliaryField := by
  let : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  let : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  exact standardBorel_retract (encode := fun J : AuxiliaryField => J.rep)
    (Lib.N21_2Fin.measurable_rep commonPeriod_pos)
    (Lib.N21_2Fin.measurable_reduce _) (Lib.N21_2Fin.reduce_rep commonPeriod_pos)

def wallCode (W : S10.Wall) : ST3.Loop × Sph × ℤ := (W.loop, W.leftPoint, W.level)
def wallDecode (w : ST3.Loop × Sph × ℤ) : S10.Wall := ⟨w.1, w.2.1, w.2.2⟩

theorem measurable_wallCode : Measurable wallCode := comap_measurable _
theorem measurable_wallDecode : Measurable wallDecode :=
  measurable_comap_iff.mpr measurable_id

theorem wall_standardBorel : StandardBorelSpace S10.Wall := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  exact standardBorel_retract measurable_wallCode measurable_wallDecode (fun _ => rfl)

def arcCode (a : ArcData) : Curve × ℤ := (a.arc, a.level)
def arcDecode (a : Curve × ℤ) : ArcData := ⟨a.1, a.2⟩

theorem measurable_arcCode : Measurable arcCode := comap_measurable _
theorem measurable_arcDecode : Measurable arcDecode :=
  measurable_comap_iff.mpr measurable_id

theorem arc_standardBorel : StandardBorelSpace ArcData :=
  standardBorel_retract measurable_arcCode measurable_arcDecode (fun _ => rfl)

theorem palm_standardBorel : StandardBorelSpace PalmSample := by
  let := auxiliary_standardBorel
  let := wall_standardBorel
  let : Nonempty S10.Wall := ⟨defaultWall⟩
  infer_instance

theorem arcSample_standardBorel : StandardBorelSpace ArcSample := by
  let := palm_standardBorel
  let := arc_standardBorel
  infer_instance

theorem measurable_option_getD {X : Type} [MeasurableSpace X] (d : X) :
    Measurable (fun o : Option X => o.getD d) := by
  convert Lib.N34_2.measurable_option_elim measurable_id d using 1
  funext o
  cases o <;> rfl

theorem measurable_arcAt {B : Window} (h : ArcEnumerator B (arcEnumeration B)) (n : ℕ) :
    Measurable (fun W => arcAt B W n) := by
  apply measurable_comap_iff.mpr
  exact ((measurable_option_getD _).comp ((measurable_pi_apply n).comp h.1)).prodMk
    measurable_wallCode.snd.snd

theorem measurable_arcSelected {B : Window}
    (h : ArcEnumerator B (arcEnumeration B)) (n : ℕ) :
    MeasurableSet {x : PalmSample | (arcEnumeration B x.2 n).isSome} := by
  have hm : Measurable (fun x : PalmSample => arcEnumeration B x.2 n) :=
    ((measurable_pi_apply n).comp h.1).comp measurable_snd
  have he : {x : PalmSample | (arcEnumeration B x.2 n).isSome} =
      (fun x : PalmSample => arcEnumeration B x.2 n) ⁻¹' {o | o ≠ none} := by
    ext x
    change (arcEnumeration B x.2 n).isSome = true ↔ arcEnumeration B x.2 n ≠ none
    cases arcEnumeration B x.2 n <;> simp
  rw [he]
  exact hm (Lib.N34_2.measurableSet_option_ne_none _)

end CriticalFK.P206
