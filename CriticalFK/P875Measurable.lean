import CriticalFK.P1115
import CriticalFK.P876Repair

/-! P875: the stable chart event of the corrected interface is Borel, so a corrected chart law
different from zero has actual retained samples of positive outer mass. Follows P536 and P1115. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P875
open I01

theorem pieceInputs_toBase (x : PalmSample) (p : MosaicPiece x) :
    P876.pieceInputs (P536.toBase x p) = P876.pieceInputs p := by
  have hi := P536.inputs_toBase x p
  obtain ⟨q,a,b,z,w,l,i,j⟩ := p
  cases q with
  | bridge _ _ => exact congrArg (List.map fun l : List (ℕ × ℕ) => l.map fun a => (a.1,0)) hi
  | _ => exact hi

/-- One interface of a piece. -/
def port {x : PalmSample} (q : BoundaryPort) (z : MosaicPiece x) : List (ℕ × ℕ) :=
  ((if q.2.1 then z.outputs else P876.pieceInputs z)[q.2.2]?).getD []

theorem port_toBase (q : BoundaryPort) (x : PalmSample) (z : MosaicPiece x) :
    port q (P536.toBase x z) = port q z :=
  congrArg₂ (fun a c : List (List (ℕ × ℕ)) => ((if q.2.1 then a else c)[q.2.2]?).getD [])
    (P536.outputs_toBase x z) (pieceInputs_toBase x z)

theorem interface_eq (P : ℝ) (h : ℕ) (x : PalmSample) (m : MosaicMarks) (q : BoundaryPort) :
    P876.interface x P h m q =
      (((P536.codeOf P h x m).2.2.2[q.1]?).map (port q)).getD [] := by
  have he : (P536.codeOf P h x m).2.2.2[q.1]? =
      ((finiteMosaicPieces x P h m)[q.1]?).map (P536.toBase x) := List.getElem?_map
  unfold P876.interface
  rw [he]
  cases (finiteMosaicPieces x P h m)[q.1]? with
  | none => rfl
  | some z => exact (port_toBase q x z).symm

theorem code_congr {x y : PalmSample} {P : ℝ} {h : ℕ} {m n : MosaicMarks}
    {G : List (List ℕ)} (hc : P536.codeOf P h x m = P536.codeOf P h y n)
    (hk : chartMarkKeys x h = chartMarkKeys y h) :
    P876.codeOf x P h m G = P876.codeOf y P h n G := by
  have hi : P876.interface x P h m = P876.interface y P h n := by
    funext q
    rw [interface_eq, interface_eq, hc]
  unfold P876.codeOf P876.rowsOf chartKey
  simp only [hi, hk]

theorem realized_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => P876.Realized c z.1 P z.2 := by
  refine (P1115.admissible_measurable P c.key.requests).and ?_
  refine P564.measurable_fibres _ ((P536.codeOf_measurable P c.key.requests).prodMk
    ((P536.chartKeys_measurable c.key.requests).comp measurable_fst)) fun z z' he => ?_
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  exact congrArg (· = c) (code_congr h1 h2)

/-- Samples at which the code is realized from some size on. -/
def stableEvent {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound : ℕ) : Set (Ω × MosaicMarks) :=
  {z | ∀ᶠ j in atTop, boundedChartMarks c bound z.2 ∧
    P876.Realized c (p.finite j z.1) (p.scale j) z.2}

theorem stableEvent_measurable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) :
    MeasurableSet (stableEvent p c bound) := by
  simp only [stableEvent, eventually_atTop, ofPred_exists, ofPred_forall]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and
    ((realized_measurable c (p.scale j)).comp
      (((hp.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd)))

/-- The actual samples of chart number k: stable realization and retention. -/
def samples {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (buffers : S12.PrivateBuffers B ST1.Sphere) (k : ℕ) : Set (Ω × MosaicMarks) :=
  {z | z ∈ stableEvent p (chartIndex k).1 (chartIndex k).2 ∧
    RetainedChart p buffers (chartIndex k).1 z}

/-- `RetainedChart` need not be measurable here: only the stable event has to be. -/
theorem samples_ne_zero {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (hp : IsMarkedPrimaryExtraction p) {B : ℕ}
    (buffers : S12.PrivateBuffers B ST1.Sphere) (k : ℕ) (hk : P876.law p buffers k ≠ 0) :
    P876.Compilable (chartIndex k).1 ∧
      (p.law.prod mosaicMarkLaw) (samples p buffers k) ≠ 0 := by
  have hc : P876.Compilable (chartIndex k).1 := by
    by_contra hn
    exact hk (ite_eq_right hn)
  refine ⟨hc, fun h => hk ?_⟩
  have hl : P876.law p buffers k = ((p.law.prod mosaicMarkLaw).restrict
      (stableEvent p (chartIndex k).1 (chartIndex k).2)).restrict
        {z | RetainedChart p buffers (chartIndex k).1 z} := ite_eq_left hc
  rw [hl, Measure.restrict_eq_zero,
    Measure.restrict_apply' (stableEvent_measurable p hp _ _)]
  refine measure_mono_null (fun z hz => ?_) h
  exact ⟨hz.2, hz.1⟩

#print axioms realized_measurable
#print axioms stableEvent_measurable
#print axioms samples_ne_zero

end CriticalFK.P875
