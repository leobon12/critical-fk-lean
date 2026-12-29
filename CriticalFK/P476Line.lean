import CriticalFK.P476Off
import CriticalFK.P476Arc
import CriticalFK.S44StatementsLine

/-! Assembly of the directed-line identity. `MixedSource` is the endpoint clause
now named `S44.Q16_source`; `P476Trunk` supplies the final named-input theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P476
open S05 S07

/-- The source clause of task M, definitionally equal to `S44.Q16_source`. -/
def MixedSource : Prop := ∀ ρ : Measure (ℝ × ℝ), S44.SplitLaw ρ →
  ∀ᵐ p ∂S44.cutMix ρ, (cutReadout 2 p).exploration.geometry.trunk 0 = p.1.1.2

theorem marked_tours (H : S44.Line_trace) {P : Measure S10.MarkSample}
    (hP : S10.OrdinaryMarks P) (c : ℝ) :
    ∀ᵐ w ∂P.prod (S44.levelLaw (c * S10.heightGap)), ∀ j,
      S44.LoopTours c w.1.2.1 (w.1.2.2 j) w.2 := by
  have := hP.1
  have := P166.gff_prob (c * S10.heightGap)
  refine ae_all_iff.2 fun j => ?_
  have hL : Measurable fun m : S10.MarkSample => (m.2.1, m.2.2 j) :=
    measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  have hC : MeasurableSet S04.boundaryCircle :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  refine P212.ae_image hL (H c _ (P212.prob_map hL) ?_)
  refine (ae_map_iff hL.aemeasurable ?_).2 (hP.2.mono fun m hm => P212.ordinary_marks hm j)
  exact (measurable_fst hC).inter ((measurable_snd hC).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl)

theorem line_at_sample {d : MarkedD} {c : ℝ} {J : Fld dWin}
    (hT : S44.LoopTours c d.1.2 d.2 J)
    (hR : CornerRegular (branchPath (S44.branchInField d (c * S10.heightGap) J)))
    (hC : CompletedSimpleTrunk (S44.branchInField d (c * S10.heightGap) J))
    (hS : (S44.branchInField d (c * S10.heightGap) J).exploration.geometry.trunk 0 = d.1.2)
    (hO : ∀ t : ℝ≥0, (t : ℝ≥0∞) < duration 2 d (S44.signedExploration (c * S10.heightGap) d.1.2 d.2 J).geometry →
      ¬ S44.InTour (S44.signedExploration (c * S10.heightGap) d.1.2 d.2 J).geometry
        (completeAt 2 d (S44.signedExploration (c * S10.heightGap) d.1.2 d.2 J).geometry t))
    (hp : (S10.branch dWin c (pt d.1.2) (pt d.2) J).Simple)
    (hs : (S10.branch dWin c (pt d.1.2) (pt d.2) J).start = pt d.1.2)
    (hf : (S10.branch dWin c (pt d.1.2) (pt d.2) J).finish = pt d.2) :
    S10.branch dWin c (pt d.1.2) (pt d.2) J = Curve.ofFun fun u =>
      pt (completedTrunk (S44.branchInField d (c * S10.heightGap) J)
        (u.toNNReal * (S44.branchInField d (c * S10.heightGap) J).exploration.lifetime.toNNReal)) := by
  let b := S44.branchInField d (c * S10.heightGap) J
  have hl : 0 < b.exploration.lifetime := hR.1
  have hfin : b.exploration.lifetime < ⊤ := hR.2.1
  have hEnd : completedTrunk b b.exploration.lifetime.toNNReal = d.2 := by
    rw [completedTrunk_after b _ (le_of_eq (ENNReal.coe_toNNReal hfin.ne).symm)]
    rfl
  apply curve_eq_trunk hp hC hl hfin
  · rw [completedTrunk_before b 0 (by simpa using hl), hS, hs]
  · rw [hEnd, hf]
  · intro t ht
    by_cases hlt : (t : ℝ≥0∞) < b.exploration.lifetime
    · rw [completedTrunk_before b t hlt, hT.2.1]
      right
      refine ⟨_, ⟨completeAt 2 d (S44.signedExploration (c * S10.heightGap) d.1.2 d.2 J).geometry t,
        hO t hlt, rfl⟩, ?_⟩
      exact congrArg pt (congrFun (congrFun (P155.s_trace (ds := d.1.1) (ds' := (0, 0, 0))) _) _)
    · rw [completedTrunk_after b t (le_of_not_gt hlt), hT.2.1]
      exact Or.inl rfl

/-- Assembly with the source clause explicit; `Line_trunk_of` in `P476Trunk`
uses the named statement `S44.Q16_source` for this last input. -/
theorem line_trunk_of_source (H : S44.CritMap_exists) (HT : S44.Q13_transport)
    (HL : S44.Line_trace) (HC : S44.Q17_clock) (HQ : S44.Q16_curve)
    (HS : MixedSource) : S44.Line_trunk := by
  intro P hP hRead c
  apply ae_all_iff.2
  intro j
  have hReg := cut_transfer HT hP hRead (c * S10.heightGap) j
    (R := fun p => CornerRegular (branchPath (cutReadout 2 p)))
    (fun ρ hρ => (HC ρ hρ).mono fun _ h => h.1)
  have hCurve := cut_transfer HT hP hRead (c * S10.heightGap) j
    (R := fun p => CompletedSimpleTrunk (cutReadout 2 p))
    (fun ρ hρ => (HQ ρ hρ).mono fun _ h => h.1)
  have hSource := cut_transfer HT hP hRead (c * S10.heightGap) j
    (R := fun p => (cutReadout 2 p).exploration.geometry.trunk 0 = p.1.1.2) HS
  have hOff := marked_complete_off H HT hP (c * S10.heightGap) j
  filter_upwards [hReg, hCurve, hSource, hOff, marked_tours HL hP c,
    P212.raw_marks hP c] with w hr hq hs ho ht hp
  exact line_at_sample (d := markedPair j w.1) (c := c) (J := w.2)
    (ht j) hr hq hs ho (hp j).1 (hp j).2.1 (hp j).2.2.1

end CriticalFK.P476
