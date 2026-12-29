import CriticalFK.P1081Plan
import CriticalFK.P1150Arc
import CriticalFK.P1016Geometry
import CriticalFK.P1013Geometry
import CriticalFK.P223Loops

/-! P1181: the counted bad event is null measurable. For valid walls the arc
condition is a Borel condition on the two loops and the two marked sides; the
difference of the real heights is read from the measurable Palm lifts, because
the common representative cancels. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1181
open S10 P801 P1081

/-- For valid walls: the second loop meets the first side, and it meets the first
loop or the other side. A full turn with one contact is included. -/
theorem arc_iff_loops {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) (s t : Side) :
    ProperBoundaryComponent (W.side s) (V.side t) ↔
      (V.loop.trace ∩ W.side s).Nonempty ∧
        ((V.loop.trace ∩ W.loop.trace).Nonempty ∨
          (V.loop.trace ∩ W.side s.opp).Nonempty) := by
  have hs := P209.sides hW s
  rw [P1150.arc_iff hs.openA ⟨_, P205.sideChart_spec hV t⟩, P1016.side_frontier hV t]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, hn⟩
    by_cases hl : x ∈ W.loop.trace
    · exact Or.inl ⟨x, hx, hl⟩
    · exact Or.inr ⟨x, hx, (hs.union ▸ hl : x ∈ W.side s ∪ W.side s.opp).resolve_left hn⟩
  · rintro (⟨x, hx, hl⟩ | ⟨x, hx, ho⟩)
    · exact ⟨x, hx, fun h => hs.disjA.le_bot ⟨h, hl⟩⟩
    · exact ⟨x, hx, fun h => hs.disj.le_bot ⟨h, ho⟩⟩

/-- The Borel form of the arc condition. -/
def ArcSet (s : Side) : Set (S10.Wall × S10.Wall) :=
  {p | (p.2.loop.trace ∩ p.1.side s).Nonempty ∧
    ((p.2.loop.trace ∩ p.1.loop.trace).Nonempty ∨
      (p.2.loop.trace ∩ p.1.side s.opp).Nonempty)}

theorem measurableSet_arcSet (s : Side) : MeasurableSet (ArcSet s) := by
  have hl : Measurable fun p : S10.Wall × S10.Wall => p.2.loop :=
    P223.measurable_wall_loop.comp measurable_snd
  have hk : Measurable fun p : S10.Wall × S10.Wall => p.1.loop :=
    P223.measurable_wall_loop.comp measurable_fst
  exact ((hl.prodMk measurable_fst) (P223.measurable_loop_meet_side s)).inter
    (((hl.prodMk hk) P223.measurable_loops_meet).union
      ((hl.prodMk measurable_fst) (P223.measurable_loop_meet_side s.opp)))

/-- The real height of a side in the lift selected at the wall, minus the value of
that lift at a test of mass one. -/
def normHeight (L : PalmSample → PlaneField) (φ : PlaneTest) (s : Side)
    (x : PalmSample) : ℝ := x.2.datum s - L x φ

theorem measurable_normHeight {L : PalmSample → PlaneField} (hL : Measurable L)
    (φ : PlaneTest) (s : Side) : Measurable (normHeight L φ s) := by
  have hz : Measurable fun x : PalmSample => x.2.level :=
    P206.measurable_wallCode.snd.snd.comp measurable_snd
  have hd : Measurable fun x : PalmSample => x.2.datum s :=
    (measurable_of_countable fun k : ℤ => sideHeight (integerHeight k) s).comp hz
  exact hd.sub ((Lib.N25_2.measurable_eval φ).comp hL)

/-- The Borel set which agrees with the bad event at almost every counted pair. -/
def BadSet (L M : PalmSample → PlaneField) (φ : PlaneTest) : Set CountedPair :=
  ⋃ s : Side, ⋃ t : Side,
    {y | 2 * heightGap ≤ |normHeight L φ s ((y.1.1, y.1.2.1), y.2.1) -
      normHeight M φ t ((y.1.1, y.1.2.2), y.2.2)|} ∩ {y | y.2 ∈ ArcSet s}

theorem measurableSet_badSet {L M : PalmSample → PlaneField} (hL : Measurable L)
    (hM : Measurable M) (φ : PlaneTest) : MeasurableSet (BadSet L M φ) := by
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, by
    intro a b; cases a <;> cases b <;> simp⟩⟩
  refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => ?_
  have h1 : Measurable fun y : CountedPair =>
      normHeight L φ s ((y.1.1, y.1.2.1), y.2.1) :=
    (measurable_normHeight hL φ s).comp
      ((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd.fst)
  have h2 : Measurable fun y : CountedPair =>
      normHeight M φ t ((y.1.1, y.1.2.2), y.2.2) :=
    (measurable_normHeight hM φ t).comp
      ((measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd.snd)
  exact (measurableSet_le measurable_const (h1.sub h2).abs).inter
    (measurable_snd (measurableSet_arcSet s))

/-- The side mean in the fixed representative, read from the lift at the wall. -/
theorem mean_eq {J : AuxiliaryField} {S : WallSystem} {W : S10.Wall} (hW : W.Valid)
    (hl : LiftAtWall J W (liftAtWall J W)) {L : PalmSample → PlaneField}
    (he : L ((J, S), W) = liftAtWall J W) {φ : PlaneTest} (hφ : mass φ = 1) (s : Side) :
    realSideMean J.rep W s = normHeight L φ s ((J, S), W) + J.rep φ := by
  have h := (P205.actualLevel_eq hW (Lib.N21_2Fin.reduce_rep commonPeriod_pos J) hl hφ).2
  simp only [realSideMean, normHeight, h, he, S10.Wall.datum, sideHeight]
  ring

/-- What each marginal gives at almost every sample. -/
theorem marginal {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q)
    {L : PalmSample → PlaneField}
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) :
    ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → W.Valid ∧
      LiftAtWall x.1 W (liftAtWall x.1 W) ∧ L (x, W) = liftAtWall x.1 W := by
  filter_upwards [hQ.2.2.1, P1013.ae_wallCampbell_iff.1 hQ.2.2.2.2.2.2.1,
    P1013.ae_wallCampbell_iff.1 he] with x hv hl he W hW
  exact ⟨(hv.1.1 W hW).1, hl W hW, he W hW⟩

theorem Gap2_of : P1081.Gap2 := by
  intro p Q R hQ hR hgQ hgR K L hK hL heK heL
  obtain ⟨-, A, hA, hAe, -⟩ := hgQ
  obtain ⟨-, B, hB, hBe, -⟩ := hgR
  obtain ⟨φ, hφ, -⟩ := P205.exists_mass_one (0 : ℂ) one_pos
  have hl := marginal hQ hAe
  have hr := marginal hR hBe
  rw [← heK] at hl
  rw [← heL] at hr
  have hl' := P206.ae_conditional_product_left (η := L) hl
  have hr' := P206.ae_conditional_product_right (κ := K) hr
  refine (measurableSet_badSet hA hB φ).nullMeasurableSet.congr ?_
  have key : ∀ᵐ y ∂pairCampbell (auxiliaryLaw.compProd (K.prod L)),
      (y ∈ BadSet A B φ ↔ ¬ CountedCrosscut y) := by
    refine ae_pairCampbell_iff.2 ?_
    filter_upwards [hl', hr'] with x hx hy W V hW hV
    obtain ⟨vW, lW, eW⟩ := hx W hW
    obtain ⟨vV, lV, eV⟩ := hy V hV
    have hd : ∀ s t, realSideMean x.1.rep W s - realSideMean x.1.rep V t =
        normHeight A φ s ((x.1, x.2.1), W) - normHeight B φ t ((x.1, x.2.2), V) := by
      intro s t
      rw [mean_eq vW lW eW hφ s, mean_eq vV lV eV hφ t]
      ring
    simp only [CountedCrosscut, BadSet, mem_iUnion, mem_inter_iff, mem_ofPred_eq, not_forall,
      not_not, exists_prop, hd]
    refine exists_congr fun s => exists_congr fun t => and_congr_right fun _ => ?_
    exact (arc_iff_loops vW vV s t).symm
  filter_upwards [key] with y hy
  exact propext hy

end CriticalFK.P1181
