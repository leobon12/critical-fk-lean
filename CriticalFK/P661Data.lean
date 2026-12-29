import CriticalFK.P661Above

/-! P661: the limit coordinates of the extraction of I01, written from the pair of fans. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The objects which a placement gives. Data only. -/
structure Raw (Z : Type) (Y : Type) [MeasurableSpace Y] where
  law : Measure Y
  scale : ℕ → ℝ
  x : ℕ → Y → PalmSample
  q : Y → Bool × ℝ × (Bool → Z)
  e : Y → Bool → SphereClosureMap
  H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (x j y).2.1.1.1).1.val ≃ₜ ST1.Sphere

section raw
variable {Y : Type} [MeasurableSpace Y] (Φ : FanSpace T Z) (R : Raw Z Y)

def Raw.node (A : S12.Address) (y : Y) : Unit ⊕ S12.PrimaryNode := .inr (treeLim Φ (R.q y) A)

/-- A measurable version of the limit tree. -/
def Raw.tree (y : Y) : S12.PrimaryInput := fun A => if h : AEMeasurable (R.node Φ A) R.law then h.mk _ y else R.node Φ A y

def inheritedOf : Unit ⊕ S12.PrimaryNode → Option (S11.TargetInterval ℝ)
  | .inl _ => none
  | .inr v => if v.2.2.2.1 = 0 then some ⟨0, 1⟩ else none

/-- What is read from the node at an address, by the number `n` of the time. -/
def readNode (n : ℕ) : Unit ⊕ S12.PrimaryNode → ℝ
  | .inl _ => 0
  | .inr v => v.2.2.2.2.2.2.1 (Real.toNNReal (((Encodable.decode (α := ℚ) n).getD 0 : ℚ) : ℝ)) 0

def Raw.limit (y : Y) : PrimaryLimit where
  tree := R.tree Φ y
  route _ _ _ := GMCTilings.stepPath 1 fun _ => 0
  cell A := closureExtension (R.e y (sideOf A).1) '' (Φ.view ((R.q y).2.2 (sideOf A).1) (sideOf A).2 '' Metric.closedBall 0 1)
  inherited A := inheritedOf (R.tree Φ y A)
  ordinary _ := univ
  targets A j := entryAt Φ ((R.q y).2.2 (sideOf A).1) (sideOf A).2 j
  sources n := match Encodable.decode (α := S12.Address) n with
    | none => 0
    | some A => Φ.marks ((R.q y).2.2 (sideOf A).1) (sideOf A).2 0
  read n := readNode n.unpair.2 (R.tree Φ y ((Encodable.decode (α := S12.Address) n.unpair.1).getD []))

/-- The extraction. -/
def Raw.data : PrimaryData Y where
  law := R.law
  scale := R.scale
  finite := R.x
  limit := R.limit Φ
  placement := R.H

theorem Raw.sources_encode (y : Y) (A : S12.Address) :
    (R.limit Φ y).sources (Encodable.encode A) = Φ.marks ((R.q y).2.2 (sideOf A).1) (sideOf A).2 0 := by
  simp [Raw.limit]

/-- All convergence at one sample. -/
def Raw.Conv (y : Y) : Prop := ∀ A, Tendsto (fun j => finitePrimary (R.x j y) (R.scale j) (pairAreaUnit (R.scale j)) A) atTop
  (𝓝 (R.node Φ A y))

end raw

/-- One side at one sample: numbers, targets and nodes are regular. -/
structure GoodSide (Φ : FanSpace T Z) (z : Z) : Prop where
  marks : GoodMarks Φ z
  dense : ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks z b (n + 1) ∈ Ioo u v
  regular : ∀ a, S07.CornerRegular (Φ.path z a)
  one : ∀ a, S07.perimeter (Φ.path z a) 0 = 1

section facts
variable {Y : Type} [MeasurableSpace Y] {Φ : FanSpace T Z} {R : Raw Z Y}

theorem limPath_start (v : S07.CornerPath) (L : ℝ) : limPath v L 0 0 + limPath v L 0 1 = L * S07.perimeter v 0 := by
  rw [limPath_apply]
  simp [S07.perimeter, mul_add]

/-- The coordinates of the version at one good sample. -/
theorem limit_facts {y : Y} (h : ∀ A, R.tree Φ y A = R.node Φ A y) (h0 : Φ.start = none) (hg : ∀ s, GoodSide Φ ((R.q y).2.2 s))
    (A : S12.Address) :
    (R.limit Φ y).perimeter A = (R.q y).2.1 * Φ.size ((R.q y).2.2 (sideOf A).1) (sideOf A).2 ∧
    (R.limit Φ y).positive A = Φ.positive ((R.q y).2.2 (sideOf A).1) (sideOf A).2 ∧
    ((R.limit Φ y).inherited A = if Φ.Fresh ((R.q y).2.2 (sideOf A).1) (sideOf A).2 then none else some ⟨0, 1⟩) ∧
    ((R.limit Φ y).fresh A ↔ Φ.Fresh ((R.q y).2.2 (sideOf A).1) (sideOf A).2) := by
  have hn : (R.limit Φ y).node A = some (treeLim Φ (R.q y) A) := by
    unfold PrimaryLimit.node
    have : (R.limit Φ y).tree A = .inr (treeLim Φ (R.q y) A) := h A
    rw [this]
  have h1 : (R.limit Φ y).perimeter A = (R.q y).2.1 * Φ.size ((R.q y).2.2 (sideOf A).1) (sideOf A).2 := by
    unfold PrimaryLimit.perimeter
    rw [hn]
    change limPath _ _ 0 0 + limPath _ _ 0 1 = _
    rw [limPath_start, (hg _).one, mul_one]
  have h2 : (R.limit Φ y).positive A = Φ.positive ((R.q y).2.2 (sideOf A).1) (sideOf A).2 := by
    unfold PrimaryLimit.positive; rw [hn]; rfl
  have h3 : (R.limit Φ y).inherited A = if Φ.Fresh ((R.q y).2.2 (sideOf A).1) (sideOf A).2 then none else some ⟨0, 1⟩ := by
    change inheritedOf (R.tree Φ y A) = _
    rw [h A]
    change (if (if Φ.Fresh _ _ then _ else (0 : ℝ)) = 0 then _ else _) = _
    split_ifs with h4 h5 h5
    · exact absurd h5 ((hg _).marks.1 _ _).1.ne'
    · rfl
    · rfl
    · exact absurd rfl h5
  refine ⟨h1, h2, h3, ?_⟩
  unfold PrimaryLimit.fresh
  rw [h2, h3]
  constructor
  · rintro (rfl | h4 | h4)
    · exact root_fresh h0 _
    · exact positive_fresh h0 h4
    · by_contra h5
      simp only [h5, ite_false] at h4
      have : (1 / 2 : ℝ) ∈ S11.inheritedTargets id (some (⟨0, 1⟩ : S11.TargetInterval ℝ)) := by
        change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
        norm_num
      rw [h4] at this; exact this
  · intro h4
    right; right
    simp only [h4, ite_true]; rfl

end facts

end CriticalFK.P661
