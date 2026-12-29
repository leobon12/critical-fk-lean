import CriticalFK.P476Domination
import CriticalFK.P476Regular
import CriticalFK.P131Typical

/-! Reading the parameter of a marked disk and selecting a dominating mixture. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P476
open S04 S05 S07

def diskSplit (d : MarkedD) : ℝ × ℝ :=
  let s := ((d.1.1.2.2 : Measure ℂ) univ).toReal
  let u := lengthTurn d.1.1.2.2 d.1.2 d.2
  (s * u, s * (1-u))

theorem measurable_diskSplit : Measurable diskSplit := by
  have ms : Measurable fun d : MarkedD => ((d.1.1.2.2 : Measure ℂ) univ).toReal :=
    (P91.measurable_mass.comp measurable_fst.fst.snd.snd).ennreal_toReal
  exact (ms.mul P131.measurable_lengthTurn).prodMk
    (ms.mul (measurable_const.sub P131.measurable_lengthTurn))

theorem diskSplit_eq {d : MarkedD} {z : ℝ × ℝ} (H : P228.Parent d z) : diskSplit d = z := by
  have hs := H.total
  have ht : z.1 / (z.1 + z.2) ∈ Ico (0 : ℝ) 1 :=
    ⟨(div_pos H.left hs).le, (div_lt_one hs).2 (by linarith [H.right])⟩
  have he : lengthTurn d.1.1.2.2 d.1.2 d.2 = z.1 / (z.1 + z.2) := by
    rw [H.target, P91.coord_eq hs H.length, P91.turn_label hs H.length H.source ht]
  simp only [diskSplit, H.length.2.1, ENNReal.toReal_ofReal hs.le, he]
  apply Prod.ext <;> dsimp <;> field_simp
  ring

def markedPair (j : ℕ) (m : S10.MarkSample) : MarkedD := ((m.1,m.2.1),m.2.2 j)

theorem measurable_markedPair (j : ℕ) : Measurable (markedPair j) :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply j).comp measurable_snd.snd)

theorem readable_mixture {P : Measure S10.MarkSample} (hP : S10.OrdinaryMarks P)
    (hR : S10.ReadableMarks P) (j : ℕ) :
    S44.SplitLaw ((P.map (markedPair j)).map diskSplit) ∧
    P.map (markedPair j) ≪ ((P.map (markedPair j)).map diskSplit).bind (J 2) := by
  let μ := P.map (markedPair j)
  have := hP.1
  have : IsProbabilityMeasure μ := P212.prob_map (measurable_markedPair j)
  have h := readable_domination (μ := μ) (P101.measurable_J (Or.inr rfl))
    measurable_diskSplit F04.measurableSet_positiveQuadrant
    (fun z hz => (P228.ae_parent P158.l44 hz).mono fun d hd => diskSplit_eq hd) ?_
  · exact ⟨⟨P212.prob_map measurable_diskSplit, h.1⟩, h.2⟩
  · intro R hRm h
    exact (ae_map_iff (measurable_markedPair j).aemeasurable hRm).2 (hR j R h)

end CriticalFK.P476
