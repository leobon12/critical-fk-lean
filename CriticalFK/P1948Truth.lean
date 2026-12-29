import CriticalFK.P1948Codes
import CriticalFK.P1888Near
import CriticalFK.P595Scheme

/-! P1948: the numbers of the map (`truth`) and of a finite disk (`cost`), and the coordinates of the payload as answers of the finite disk. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open I01 P1768 P1586

/-! ### One finite map -/

/-- Passage cost, or extremal length if e, of the test q with buffer r in the whole map, drawn through f. -/
def truth {k : ℕ} (x : FiniteSample k) (f : C(ST1.Sphere,ST1.Sphere)) (e : Bool) (T : ℝ) (q r : ℕ) : ℝ≥0∞ :=
  if e then (placedLength (fun _ => f) fun _ => T).value 0 q r else
    (placedPassage (fun _ => ⟨k,x⟩) (fun _ => f) fun _ => T).value 0 q r

/-- The same inside the disk of c, for all drawings which fit the code. -/
def cost {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (C : Code) (e : Bool) (T : ℝ) (q r : ℕ) : ℝ≥0∞ :=
  if e then curveCost x c C q r T else walkCost x c C q r true T

/-- The drawing of the points of the map through a homeomorphism of the sphere. -/
def draws {k : ℕ} (x : FiniteSample k) (f : ST1.Sphere ≃ₜ ST1.Sphere) (p : ST1.FlagSphere (ST1.representative x.1.1).1.val) : ST1.Sphere :=
  f (ST4.uniformization (ST1.representative x.1.1).1 x.1.2 p)

/-- Every named piece of the disk lies, with its star, at its outer place. -/
def Placed {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (C : Code)
    (ψ : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.Sphere) : Prop :=
  ∀ w ∈ C.1, ψ '' star x c.disk (pieceCell x c w.1) ⊆ ballUnion w.2.2

/-- The flags which come into A belong to the disk. -/
def Within {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))
    (ψ : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.Sphere) (A : Set ST1.Sphere) : Prop :=
  ∀ t, (ψ '' range (ST1.flagInclusion (ST1.representative x.1.1).1.val t) ∩ A).Nonempty → t ∈ c.disk.flags

/-- A point outside of the disk lies near A. -/
def Beyond {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))
    (ψ : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.Sphere) (A : Set ST1.Sphere) (δ : ℝ) : Prop :=
  ∃ y ∉ ψ '' inner x c.disk, ∃ y' ∈ A, dist y y' < δ

section Reading
variable {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (T : (ℕ → ℝ) × (ℕ → ℝ))

theorem reading_encode (Q : Query) : reading x c T (Encodable.encode Q) = answer x c T Q := by simp [reading]

theorem reading_member (w : Piece) (n : ℕ) : reading x c T (memberBit w n) = if Member x c w n then 1 else 0 := reading_encode ..

theorem reading_cover (C : Code) : reading x c T (coverBit C) = if Covers x c C then 0 else 1 := reading_encode ..

theorem reading_cost {m : ℕ} (hu : (named m).2.2 = c.disk.blue) (q l : ℕ) (e : Bool) :
    reading x c T (costBit q l e m) = cost x c (named m).1 e (if e then T.2 l else T.1 l) q (named m).2.1 := by
  rw [costBit, reading_encode]
  cases e
  · simp [answer, cost, hu]
  · simp [answer, cost]

theorem member_of_small {w : Piece} {n : ℕ} (h : reading x c T (memberBit w n) < 2 / 3) : ¬ Member x c w n := by
  intro hm
  rw [reading_member, ite_eq_left hm] at h
  exact absurd h (not_lt.2 (ENNReal.div_le_of_le_mul (by norm_num)))

theorem covers_of_small {C : Code} (h : reading x c T (coverBit C) < 2 / 3) : Covers x c C := by
  by_contra hm
  rw [reading_cover, ite_eq_right hm] at h
  exact absurd h (not_lt.2 (ENNReal.div_le_of_le_mul (by norm_num)))
end Reading

/-! ### One stage of a surface -/

section Stage
variable {Ω : Type} [MeasurableSpace Ω]

/-- The stage map of the chart `marks` as a homeomorphism. -/
def stageHome (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) : ST1.Sphere ≃ₜ ST1.Sphere :=
  (primaryCoordinate x.primary ω j).symm.trans (gaugeMap .marks (x.sphere ω).1)

theorem stageHome_coe (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) :
    (⟨stageHome x ω j,(stageHome x ω j).continuous⟩ : C(ST1.Sphere,ST1.Sphere)) = surfaceMap .marks x ω j := by
  ext z
  simp [stageHome, surfaceMap, stageMap]

/-- The placement of the points of stage j is the drawing through `stageHome`. -/
theorem draws_stage (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) :
    draws (x.primary.finite j ω).2.1 (stageHome x ω j) = gaugePlacement .marks x ω j := by
  funext p
  have h := P1888.surface_point x ω j p
  have h1 := congrArg (fun g : C(ST1.Sphere,ST1.Sphere) => g (ST4.uniformization
    (ST1.representative (x.primary.finite j ω).2.1.1.1).1 (x.primary.finite j ω).2.1.1.2 p)) (stageHome_coe x ω j)
  refine h1.trans (h.trans ?_)
  simp [gaugePlacement, gaugeMap, K13.frame]

theorem truth_stage (x : RawSurfaceData Ω) (T : CostUnits) (j : ℕ) (ω : Ω) (l q r : ℕ) (e : Bool) :
    P595.side e (surfaceValues .marks x T j ω l q r) = truth (x.primary.finite j ω).2.1
      ⟨stageHome x ω j,(stageHome x ω j).continuous⟩ e (if e then T.length l j else T.passage l j) q r := by
  rw [stageHome_coe]
  cases e <;> rfl
end Stage

/-! ### The payload -/

/-- The costs in the finite payload are the reading of the block. -/
theorem costs_pair (c : FiniteChartCode) (b : Fin c.blocks) (X : PalmSample) (P : ℝ) (m : MosaicMarks) (r : LocalReading c b) :
    costsOf (actualBlockPair c b X P m r).2 = r (actualBlockAtom c b X P m,actualBlockSeeds c b X P m) := rfl

/-! ### Loop ends -/

/-- The ends of loop clauses which do not lie well inside. -/
def endList (R : Set ST1.Sphere → Prop) (q k : ℕ) : List ℕ :=
  (List.range (2 * (tests q k).loops.length)).filter fun i =>
    decide (∃ A, (tests q k).loops[i/2]? = some A ∧ ¬ R (if i % 2 = 0 then A.1 else A.2))

theorem endList_right (R : Set ST1.Sphere → Prop) (q k : ℕ) (l : List (Piece × ℕ × ℕ)) : EndsRight R q k (l,endList R q k) := by
  intro m A hA
  have hm : m < (tests q k).loops.length := (List.getElem?_eq_some_iff.1 hA).1
  have h1 : (2*m)/2 = m := by omega
  have h2 : (2*m+1)/2 = m := by omega
  have h3 : (2*m) % 2 = 0 := by omega
  have h4 : (2*m+1) % 2 ≠ 0 := by omega
  constructor <;> simp only [endList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  · rw [h1]
    simp only [ite_eq_left h3]
    exact ⟨fun ⟨_, B, hB, h⟩ => by rwa [Option.some.inj (hA.symm.trans hB)], fun h => ⟨by omega, A, hA, h⟩⟩
  · rw [h2]
    simp only [ite_eq_right h4]
    exact ⟨fun ⟨_, B, hB, h⟩ => by rwa [Option.some.inj (hA.symm.trans hB)], fun h => ⟨by omega, A, hA, h⟩⟩

/-- Twice the slack of a fine buffer is at most the slack of a coarse one. -/
theorem slack_double {k k' : ℕ} (h : 2 * k' + 1 ≤ k) : P705.slack k + P705.slack k ≤ P705.slack k' := by
  have h1 : P705.slack k ≤ P705.slack (2 * k' + 1) := P705.slack_anti h
  have h2 : P705.slack (2 * k' + 1) + P705.slack (2 * k' + 1) = P705.slack k' := by
    unfold P705.slack; push_cast; field_simp; ring
  linarith

end CriticalFK.P1948
#print axioms CriticalFK.P1948.draws_stage
#print axioms CriticalFK.P1948.truth_stage
#print axioms CriticalFK.P1948.endList_right
