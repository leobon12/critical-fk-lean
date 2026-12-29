import CriticalFK.P1080Comparison
import CriticalFK.P1170

/-! P1171: the pair sample with one marked wall of the OUTER system, and the cells of the inner
system below it, selected by a rational point, the number of sides strictly between, and the
height step. Only the outer root is ever frozen. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1171
open S10 P801 P1080

/-- A pair sample with a marked wall of the second system. -/
abbrev Marked := PairSample × S10.Wall

/-- Counting measure of the walls of the second system. -/
def outerMark (P : Measure PairSample) : Measure Marked :=
  Measure.sum fun j : ℕ => (P.restrict {x | (x.2.2 j).isSome}).map
    fun x => (x, selectedWall x.2.2 j)

/-- The marked sample of the second system alone. -/
def outerPalm (y : Marked) : PalmSample := ((y.1.1, y.1.2.2), y.2)

theorem measurable_outerPalm : Measurable outerPalm :=
  (measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd

theorem measurableSet_slot (j : ℕ) : MeasurableSet {x : PairSample | (x.2.2 j).isSome} :=
  (P203.measurableSet_wallSlot j).preimage measurable_snd.snd

theorem measurable_mark (j : ℕ) :
    Measurable fun x : PairSample => (x, selectedWall x.2.2 j) :=
  measurable_id.prodMk ((P203.measurable_selectedWall j).comp measurable_snd.snd)

/-- No measurability of the predicate is needed. -/
theorem ae_outerMark_iff {P : Measure PairSample} {A : Marked → Prop} :
    (∀ᵐ y ∂outerMark P, A y) ↔ ∀ᵐ x ∂P, ∀ V, Occurs x.2.2 V → A (x, V) := by
  let := P204.wall_measurableEq
  rw [outerMark, Measure.ae_sum_iff]
  have he (j : ℕ) :
      (∀ᵐ y ∂(P.restrict {x | (x.2.2 j).isSome}).map (fun x => (x, selectedWall x.2.2 j)), A y) ↔
        ∀ᵐ x ∂P, (x.2.2 j).isSome → A (x, selectedWall x.2.2 j) := by
    have hm : Measurable fun x : PairSample => selectedWall x.2.2 j :=
      (P203.measurable_selectedWall j).comp measurable_snd.snd
    rw [(P204.measurableEmbedding_graph hm).ae_map_iff,
      ae_restrict_iff' (measurableSet_slot j)]
    rfl
  simp_rw [he]
  rw [← ae_all_iff]
  refine eventually_congr (Eventually.of_forall fun x => ⟨fun hx V hV => ?_, fun hx j hj => ?_⟩)
  · obtain ⟨n, hn⟩ := hV
    have hh := hx n (by simp [hn])
    simpa only [selectedWall, hn, Option.getD_some] using hh
  · exact hx _ ⟨j, P203.occupied_selectedWall hj⟩

/-- Forgetting the first system gives the counted samples of the second coupling. -/
theorem map_outerPalm {R : Measure WallSample} (K L : Kernel AuxiliaryField WallSystem)
    [IsMarkovKernel K] [IsMarkovKernel L] (heL : auxiliaryLaw.compProd L = R) :
    (outerMark (auxiliaryLaw.compProd (K.prod L))).map outerPalm = wallCampbell R := by
  have hp : Measurable fun x : PairSample => ((x.1, x.2.2) : WallSample) :=
    measurable_fst.prodMk measurable_snd.snd
  have hR : (auxiliaryLaw.compProd (K.prod L)).map
      (fun x : PairSample => ((x.1, x.2.2) : WallSample)) = R := by
    have h1 : L = (K.prod L).map Prod.snd := by rw [← Kernel.snd_eq, Kernel.snd_prod]
    have h2 : auxiliaryLaw.compProd L = auxiliaryLaw.compProd ((K.prod L).map Prod.snd) := by
      rw [← h1]
    rw [← heL, h2, Measure.compProd_map measurable_snd]
    rfl
  rw [outerMark, Measure.map_sum measurable_outerPalm.aemeasurable, wallCampbell]
  congr 1
  funext j
  have hs : MeasurableSet {x : WallSample | (x.2 j).isSome} :=
    (P203.measurableSet_wallSlot j).preimage measurable_snd
  have hg : Measurable fun x : WallSample => (x, selectedWall x.2 j) :=
    measurable_id.prodMk ((P203.measurable_selectedWall j).comp measurable_snd)
  rw [Measure.map_map measurable_outerPalm (measurable_mark j), ← hR,
    Measure.restrict_map hp hs, Measure.map_map hg hp]
  rfl

/-- Sides of the system strictly between the side `s` of `W` and the side `t` of `V`. -/
def strictBetween (S : WallSystem) (V : S10.Wall) (t : Side) (W : S10.Wall) (s : Side) :
    Set (Set ST3.Sphere) :=
  {A | ∃ X r, Occurs S X ∧ X.side r = A ∧ W.side s ⊂ A ∧ A ⊆ V.side t}

/-- Index of a cell: side of the outer wall, side of the inner wall, number of a rational
point, rank, height step. -/
abbrev Idx := Side × Side × ℕ × ℕ × ℤ

def Selects (i : Idx) (y : Marked) (W : S10.Wall) : Prop :=
  Occurs y.1.2.1 W ∧ P209.rp i.2.2.1 ∈ W.side i.2.1 ∧ W.side i.2.1 ⊆ y.2.side i.1 ∧
    (strictBetween y.1.2.1 y.2 i.1 W i.2.1).encard = i.2.2.2.1 ∧
    realSideMean y.1.1.rep W i.2.1 - realSideMean y.1.1.rep y.2 i.1 =
      (i.2.2.2.2 : ℝ) * (2 * heightGap)

/-- The selected cell, empty if there is none. -/
def selCell (i : Idx) (y : Marked) : Window :=
  if h : ∃ W, Selects i y W then sideWindow h.choose i.2.1 else ⊥

end CriticalFK.P1171
