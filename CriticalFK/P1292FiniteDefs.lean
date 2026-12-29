import CriticalFK.P1292Equalizer
import CriticalFK.P659Descend
import CriticalFK.P1118Keys
import CriticalFK.P506Joined
import CriticalFK.P506Selectors
import CriticalFK.I01StatementsCoupling

/-! Finite adapters for P1292. Root signs are irrelevant below the root;
a fresh disk of perimeter zero has no descendants. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1292
open I01

/-- Query zero with the actual tape transported into the chosen cap. -/
def localFreshTree {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (P unit : ℝ) : S12.PrimaryInput :=
  match joinedDisk D.filling.2 with
  | none => S12.emptyPrimary
  | some J => callerTree (J.sample, localizedDiskSeeds x D J)
      (freshCaller (J.sample, localizedDiskSeeds x D J) J.interior true) P unit

theorem children_change_positive {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (s : Bool) :
    callerChildren x {c with positive := s} = callerChildren x c := by
  have ht : callerTrace x {c with positive := s} = callerTrace x c := rfl
  have hd : detachedCaller x {c with positive := s} = detachedCaller x c := by
    funext a
    unfold detachedCaller
    cases a.step <;> rfl
  have he : terminalCaller x {c with positive := s} = terminalCaller x c := rfl
  simp only [callerChildren, ht, hd, he]

theorem descend_change_positive {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (s : Bool)
    (a : S12.Address) (ha : a ≠ []) :
    descendCaller x {c with positive := s} a = descendCaller x c a := by
  cases a with
  | nil => exact (ha rfl).elim
  | cons i a => simp only [descendCaller, children_change_positive]

theorem freshTree_sign {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (s t : Bool)
    (P unit : ℝ) (a : S12.Address) (ha : a ≠ []) :
    callerTree x (freshCaller x D s) P unit a =
      callerTree x (freshCaller x D t) P unit a := by
  unfold callerTree
  rw [show freshCaller x D s = {freshCaller x D t with positive := s} from rfl,
    descend_change_positive x _ s a ha]

theorem freshTree_zero {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (hi : Function.Injective D.dart)
    (hp : D.filling.1 = 0) (s : Bool) (P unit : ℝ)
    (a : S12.Address) (ha : a ≠ []) :
    callerTree x (freshCaller x D s) P unit a = .inl () := by
  have hv := P656.fresh_valid (x := x) D hi s
  have hc := P659.children_zero hv hp
  cases a with
  | nil => exact (ha rfl).elim
  | cons i a => simp [callerTree, descendCaller, hc]

theorem callerMode_fst {k : ℕ} (x : FiniteSample k)
    (d : FanCaller (ST1.representative x.1.1)) : (callerMode x d).1 = d.fresh := by
  cases h : d.fresh <;> simp [callerMode, h]

theorem finiteJoint_measurable (hr : I01.BlockReadoutBorel) (hc : I01.ChartCutBorel)
    (hf : I01.FiniteFanRealization)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω) (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (j : ℕ) :
    Measurable (finiteJointAt p F c j) := by
  have hstage : Measurable (fun z : Ω × MosaicMarks => (p.finite j z.1, z.2)) :=
    ((hp.1.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd
  have hP := (hp.1.1.2.1 j).1
  have : IsProbabilityMeasure (pairLaw (p.scale j)) := (hf _ hP).2.1
  obtain ⟨x, hx⟩ := (hf _ hP).2.2.exists
  have hprimary : Measurable (fun x : PalmSample =>
      finitePrimary x (p.scale j) (pairAreaUnit (p.scale j))) := Measurable.of_eval hx.2.1
  have hblock (b : Fin c.blocks) : Measurable (fun z : Ω × MosaicMarks =>
      actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)) := by
    convert (hr.2 c b (p.scale j) (F j c b) (hp.2.1.1 j c b)).comp hstage using 1
    funext z
    rfl
  have hcut : Measurable (fun z : Ω × MosaicMarks =>
      finiteChartCut c (p.finite j z.1) (p.scale j) z.2) := by
    convert (hc c (p.scale j)).comp hstage using 1
    funext z
    rfl
  exact (hprimary.comp ((hp.1.1.2.1 j).2.1.comp measurable_fst)).prodMk
    ((Measurable.of_eval hblock).prodMk hcut)

#print axioms freshTree_sign
#print axioms freshTree_zero
#print axioms finiteJoint_measurable
end CriticalFK.P1292
