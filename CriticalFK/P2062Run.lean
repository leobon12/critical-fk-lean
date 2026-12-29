import CriticalFK.P1704Equal
import CriticalFK.P2011Defs

/-! P2062: `P2011.Run` does not read the marks of the finite maps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2062
open I01 S48 P1704

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem steps_eq (z : PalmSample) (m : Marks z) (c : FanCaller (ST1.representative z.2.1.1.1)) :
    callerSteps (remark z m).2.1 c = callerSteps z.2.1 c :=
  congrArg (fun l : List (PeelEvent (ST1.representative z.2.1.1.1)) => l.map PeelEvent.step) (callerTrace_eq z m c)

theorem near_remark {ε P u r : ℝ} (z : PalmSample) (m : Marks z) {H : ST1.FlagSphere (ST1.representative z.2.1.1.1).1.val → ST3.Sphere}
    {f : ℂ → ST3.Sphere} {c : FanCaller (ST1.representative z.2.1.1.1)} {w : Z} {a : List ℕ} {p : Prop}
    (h : CallerNear Φ ε P u r z.2.1 H f c w a p) : CallerNear Φ ε P u r (remark z m).2.1 H f c w a p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun hp => ?_⟩
  rw [steps_eq z m c]
  exact h10 hp

theorem links_remark {z : PalmSample} (m : Marks z) {w : P191.CutCode × (Bool → Seeds)}
    {e : S03.TutteSide (ST1.representative z.2.1.1.1) ≃ S03.RingDart w.1.2.2.1 w.1.2.2.2} (h : P660.Links (z,w) e) :
    P660.Links (remark z m,w) e := by
  intro side h0
  obtain ⟨J, hJ, h1⟩ := h side h0
  refine ⟨J, hJ, fun a c' h2 h3 => ?_⟩
  obtain ⟨c, h4, h5, h6, h7⟩ := h1 a c' h2 h3
  refine ⟨c, (finiteCaller_eq z m _).trans h4, h5, ?_, h7⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h6
  exact ⟨g1, g2, g3, g4, g5, (steps_eq z m c).trans g6, g7⟩

/-- **Other marks of the finite maps.** -/
theorem run_remark {P : ℕ → ℝ} {x : ℕ → PalmSample} (m : ∀ j, Marks (x j)) {q : ℝ × (Bool → Z)} {E : Bool → ST1.Sphere ≃ₜ ST1.Sphere}
    {H : ∀ j, P2011.Place (x j)} (h : P2011.Run Φ P x q E H) : P2011.Run Φ P (fun j => remark (x j) (m j)) q E H := by
  refine ⟨h.pos, h.weld, fun ε hε => ⟨(h.placed ε hε).1, fun side a => ?_⟩, ?_⟩
  · filter_upwards [(h.placed ε hε).2 side a] with j ⟨c, h1, h2⟩
    exact ⟨c, (finiteCaller_eq (x j) (m j) _).trans h1, near_remark (x j) (m j) h2⟩
  · obtain ⟨h1, h2, v, h3, h4⟩ := h.frames
    refine ⟨h1, fun _ _ => .of_forall fun _ => trivial, v, h3, fun η hη => ?_⟩
    filter_upwards [h4 η hη] with j ⟨b, lo, e, F, a1, a2, a3, a4⟩
    exact ⟨b, lo, e, F, a1, links_remark (m j) a2, a3, a4⟩

end CriticalFK.P2062
#print axioms CriticalFK.P2062.run_remark
