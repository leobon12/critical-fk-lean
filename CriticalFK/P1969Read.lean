import CriticalFK.P1969Cast
import CriticalFK.P1699Glued

/-! P1969: the embedded part of a cast with its fans: the scene of the cast is read from it. Its law: `P1969Part`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1969
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S10 (AuxiliaryField)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}

/-- The embedded part: record and frame p, with the marks n read in this frame. -/
def partOf (Φ : FanSpace T Z) (q : Core Z) (v : Pre) : EmbeddedPart := body Φ q v.1.1 (P1637.readIn v.1.1.2 v.1.2)

theorem partOf_measurable (h : IsFan Φ) : Measurable fun w : Core Z × Pre => partOf Φ w.1 w.2 :=
  Measurable.comp (g := fun v : Core Z × Draw × P1699.Marks => body Φ v.1 v.2.1 v.2.2)
    (f := fun w : Core Z × Pre => (w.1,w.2.1.1,P1637.readIn w.2.1.1.2 w.2.1.2)) (body_measurable h)
    (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk (readIn_measurable.comp (measurable_snd.fst.fst.snd.prodMk measurable_snd.fst.snd))))

/-- Free marks of the moved sphere are the free marks of the sphere, read in the frame. -/
theorem marks_moved (a : Draw) : P782.palmMarks (recordOf a).1 = (P782.palmMarks a.1.1.1).map (P1637.readIn a.2) := by
  change ST2.threeAreaMarks ((ST2.resampledState a.1.1.1.1 a.2).2 : Measure ST3.Sphere) = _
  rw [P49.resampledState_area, P49.threeAreaMarks_map]; rfl

/-- The frame of the marks n is the frame p and then the frame of the marks which are read there. -/
theorem frames {p n : P1699.Marks} (hp : ST2.DistinctMarks p) (hn : ST2.DistinctMarks n) (z : ST3.Sphere) :
    (ST2.normalizingMap n).symm z = (ST2.normalizingMap (P1637.readIn p n)).symm ((ST2.normalizingMap p).symm z) := by
  have k := P49.normalizingMap_trans hp hn
  exact (congrArg (fun g : ST3.Sphere ≃ₜ ST3.Sphere => g.symm z) k).symm

/-- **The scene of a cast is read from the fans and the embedded part.** -/
theorem reading_cast {F : (CutRecord × P1699.Marks) × AuxiliaryField → Bool × (Bool → Fld dWin)} {y : Cast} {q : Core Z} (h0 : Φ.start = none)
    (g1 : RecordGood (recordOf y.1.1.1)) (g2 : (recordOf y.1.1.1).1.2.2.2 = false) (d1 : ST2.DistinctMarks y.1.1.1.2) (d2 : ST2.DistinctMarks y.1.1.2)
    (hs : 0 < y.1.2) (hl : ∀ b, y.1.1.1.1.1.2.2.2 b = P650.nst ((F ((y.1.1.1.1.1,y.1.1.2),y.2)).2 b))
    (hr : ReadsAt y.2 (here y.1).1.2.2.1 (here y.1).2.2.1 (F ((y.1.1.1.1.1,y.1.1.2),y.2)))
    (c1 : sizedOf ζ q = (shows y.1).1) (c2 : signsOf ζ q = F ((y.1.1.1.1.1,y.1.1.2),y.2))
    (c3 : rootsOf Φ q = paired (sizedOf ζ q,loopsIn (signsOf ζ q)))
    (f1 : ∀ s a, P660.GoodStep T (Φ.node (q.2.2 s) a)) (f2 : ∀ s a, Φ.path (q.2.2 s) a ∈ P660.RankSet) :
    P1854.Reading Φ ζ q (partOf Φ q y.1) (sceneOf F y) := by
  have hlen : q.2.1 = y.1.2 := congrArg Prod.fst c1
  have hdisk : ∀ b, (ζ (q.2.2 b)).1.1 = (ringDisk y.1.1.1.1.1 y.1.1.1.1.2 b).1 := fun b => congrFun (congrArg Prod.snd c1) b
  have hfld : ∀ b, (ζ (q.2.2 b)).1.2 = (F ((y.1.1.1.1.1,y.1.1.2),y.2)).2 b := fun b => congrFun (congrArg Prod.snd c2) b
  have hroots : rootsOf Φ q = diskPair y.1.1.1.1 := by
    have k : loopsIn (signsOf ζ q) = (shows y.1).2 := by rw [c2]; exact funext fun b => (hl b).symm
    rw [c3, c1, k]; exact paired_shows y.1
  have hq : 0 < q.2.1 := by rw [hlen]; exact hs
  have hl0 : 0 < (recordOf y.1.1.1).2.1.1.1 := g1.valid.1.1
  have gl := glued_of_good (Φ := Φ) (q := q.2) (r := recordOf y.1.1.1) (u := y.1.1.1.1.2) (E := partOf Φ q y.1) h0 g1 g2 hq (fun side => by
      cases side
      · exact congrArg Prod.fst hroots
      · exact congrArg Prod.snd hroots) rfl rfl (by
      change (recordOf y.1.1.1).2.1.1.1 * Real.exp (Real.log q.2.1 - Real.log (recordOf y.1.1.1).2.1.1.1) = q.2.1
      rw [Real.exp_sub, Real.exp_log hq, Real.exp_log hl0]
      field_simp) fun A i => congrFun (congrFun (places_eq (q := q.2) f1 f2 (recordOf y.1.1.1).2.2.1) A) i
  refine ⟨?_,hlen,fun b => Prod.ext (hdisk b) (hfld b),?_,(recordOf y.1.1.1).2.2.1,gl.1,gl.2.2,fun b z => ?_⟩
  · exact (congrArg Prod.fst c2).trans hr.coin
  · change P1699.seen q.2.1 y.1.1.1 (P1637.readIn y.1.1.1.2 y.1.1.2) = P1699.seen y.1.2 y.1.1.1 (P1637.readIn y.1.1.1.2 y.1.1.2)
    rw [hlen]
  · change (ST2.normalizingMap y.1.1.2).symm (y.1.1.1.1.1.2.2.1 b z) =
      (ST2.normalizingMap (P1637.readIn y.1.1.1.2 y.1.1.2)).symm (closureExtension (P622.moveClosure (ST2.normalizingMap y.1.1.1.2) (y.1.1.1.1.1.2.2.1 b)) (z : ℂ))
    rw [P622.closure_move _ _ z.2, ext_at _ z.2]
    exact frames d1 d2 _

end CriticalFK.P1969
#print axioms CriticalFK.P1969.reading_cast
