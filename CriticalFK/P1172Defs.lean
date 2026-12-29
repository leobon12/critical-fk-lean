import CriticalFK.P660Mesh
import CriticalFK.P911Level

/-! P1172: the three estimates of P660 (rings, sweeps, ends) in ONE form, `DartFine`, about sets of sides of the finite map; the moduli `nodeS`,
`carry`, `modulus` read from the sample of the limit; the same sets for one level (`LevelFamily`). Definitions and monotonicity only. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1172
open S48 I01 S03 P660

/-! ## Finite side: one caller -/

/-- The part of the sphere of a side: the flag of a crossed side, the origin of an uncrossed one. (`S48.dartCell` for an arbitrary map.) -/
def sideCell {n : ℕ+} (M : ST1.Decorated n) : TutteSide M → Set (ST1.FlagSphere M.1.val)
  | .inl t => range (ST1.flagInclusion M.1.val t)
  | .inr q => {sideOrigin M (.inr q)}

section caller
variable {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1))

/-- The sides which the steps `l ≤ i < r` take away from the survivor. -/
def offSides (l r : ℕ) : Set (TutteSide (ST1.representative x.1.1)) :=
  {d | ∃ i z e, l ≤ i ∧ i < r ∧ stateOf x c i = some z ∧ (callerTrace x c)[i]? = some e ∧ d ∈ range z.disk.dart ∧ d ∉ range e.after.disk.dart}

/-- The sides of the survivor before the step `l`. -/
def endSides (l : ℕ) : Set (TutteSide (ST1.representative x.1.1)) := {d | ∃ z, stateOf x c l = some z ∧ d ∈ range z.disk.dart}

/-- The crossed sides of the ring which the step `l` exposes, with base number in `[lo, hi)`. -/
def ringSides (l lo hi : ℕ) : Set (TutteSide (ST1.representative x.1.1)) :=
  {d | ∃ z e, stateOf x c l = some z ∧ (callerTrace x c)[l]? = some e ∧ ∃ i : Fin (facePanel x z e).length,
    lo ≤ (facePanel x z e).baseIndex i ∧ (facePanel x z e).baseIndex i < hi ∧ ∃ u, (facePanel x z e).flag i = some u ∧ d = .inl u}

/-- The sets of sides which have to be small: short sweeps without a large step, late survivors, short slices of rings. -/
inductive Family (K : ℕ) (τ s : ℝ) : Set (TutteSide (ST1.representative x.1.1)) → Prop
  | off (l r : ℕ) (h : (r : ℝ) - l ≤ s * F05.peelingTime K)
      (hs : ∀ i e, l ≤ i → i < r → (callerTrace x c)[i]? = some e → (stepSize e.step : ℝ) ≤ s * K) : Family K τ s (offSides x c l r)
  | rest (l : ℕ) (h : (τ - s) * F05.peelingTime K ≤ l) : Family K τ s (endSides x c l)
  | ring (l lo hi : ℕ) (h : (hi : ℝ) - lo ≤ s * K) : Family K τ s (ringSides x c l lo hi)
end caller

/-- All three estimates, for the cells of sides only. -/
def DartFine : FineClause := fun _ x c place K τ s ε => ∀ B, Family x c K τ s B → Small ε (place '' ⋃ d ∈ B, sideCell _ d)

/-! ## Finite side: one level, in the darts of the source-rooted disk -/

section level
variable (x : FDisk) (b : S08.SideLengths) (w : List F14.Step)

/-- `E` is the survivor after `i` steps. -/
def Survives (i : ℕ) (E : Piece x.1) : Prop := ∃ l, Run x.1 (wholePiece x.1) b (w.take i) l ∧ l.getLast? = some E

def restDarts (i : ℕ) : Set (DiskDart x.1.2) := {d | i ≤ w.length ∧ ∃ E, Survives x b w i E ∧ d ∈ range E.dart}

def offDarts (l r : ℕ) : Set (DiskDart x.1.2) := {d | ∃ i, l ≤ i ∧ i < r ∧ i < w.length ∧ d ∈ restDarts x b w i ∧ d ∉ restDarts x b w (i + 1)}

/-- The number of the outer base before the position `q` of a ring word, counted counterclockwise (as in `I01.facePanel`). -/
def baseNumber (s : F14.Side) (runs : List ℕ) (q : ℕ) : ℕ :=
  if s = .left then ((runWord s runs).take (q + 1)).count true - 1 else runs.length - 1 - (((runWord s runs).take (q + 1)).count true - 1)

/-- The crossed darts of the ring of the step `l`, with base number in `[lo, hi)`. -/
def ringDarts (l lo hi : ℕ) : Set (DiskDart x.1.2) :=
  {d | ∃ (E : Piece x.1) (s : F14.Side) (runs : List ℕ) (C E₀ : S08.Filling)
      (e : FaceDart C.2 E₀.2 (runWord s runs).length ≃ DiskDart E.filling.2) (q : Fin (runWord s runs).length),
    Survives x b w l E ∧ w[l]? = some (.face s runs) ∧ 0 < runs.length ∧ C.1 = runs.sum ∧ E₀.1 + 2 = E.filling.1 + runs.length ∧
    IsJoin E.filling (faceFlip C.2 E₀.2) (faceNext C.2 E₀.2 (runWord s runs)) (faceCrossed C.2 E₀.2) (.inl (.inr false)) e ∧
    lo ≤ baseNumber s runs q ∧ baseNumber s runs q < hi ∧ d = E.dart (e (.inr (q, (runWord s runs)[q])))}

/-- Short sweeps without a large step, and late survivors. -/
inductive SweepFamily (τ s : ℝ) : Set (DiskDart x.1.2) → Prop
  | off (l r : ℕ) (h : (r : ℝ) - l ≤ s * F05.peelingTime x.1.1)
      (hs : ∀ i a, l ≤ i → i < r → w[i]? = some a → (stepSize a : ℝ) ≤ s * x.1.1) : SweepFamily τ s (offDarts x b w l r)
  | rest (l : ℕ) (h : (τ - s) * F05.peelingTime x.1.1 ≤ l) : SweepFamily τ s (restDarts x b w l)

/-- Short slices of rings. -/
inductive RingFamily (s : ℝ) : Set (DiskDart x.1.2) → Prop
  | ring (l lo hi : ℕ) (h : (hi : ℝ) - lo ≤ s * x.1.1) : RingFamily s (ringDarts x b w l lo hi)
end level

/-- All cells of darts whose image under `φ` is in `B` lie within `ε` of each other. -/
def HeldIn {D : S08.Filling} {α : Type} (ε : ℝ) (F : Frame D) (φ : DiskDart D.2 → α) (B : Set α) : Prop :=
  ∀ β β', φ β ∈ B → φ β' ∈ B → ∀ q ∈ F.place '' dartCell F.cap β, ∀ q' ∈ F.place '' dartCell F.cap β', dist q q' < ε

theorem HeldIn.mono {D : S08.Filling} {α : Type} {ε δ : ℝ} (h : ε ≤ δ) {F : Frame D} {φ : DiskDart D.2 → α} {B B' : Set α}
    (hB : ∀ β, φ β ∈ B' → φ β ∈ B) (H : HeldIn ε F φ B) : HeldIn δ F φ B' :=
  fun β β' hβ hβ' q hq q' hq' => (H β β' (hB β hβ) (hB β' hβ') q hq q' hq').trans_le h

/-! ## Limit side: the moduli of one node -/

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- `s` is a modulus of the node `ω` for the size `η`: the images of small and of late jumps are smaller than `η`; the trunk moves by at most `η` in the time
`s`; two boundary labels of a jump at a distance at most `s` (in the unit of the parent) have images within `η`. Everything in the plane. -/
def NodeMod (T : TreeSpace Ω) (ω : Ω) (η s : ℝ) : Prop :=
  (∀ j t a, S07.jumpEnumeration (T.path ω) j = some (t, a) → S07.jumpSize (T.path ω) j ≤ s ∨ (T.path ω).1.toReal - t ≤ s →
    ∀ u ∈ closedBall (0 : ℂ) 1, ∀ v ∈ closedBall (0 : ℂ) 1, dist (T.map ω j u) (T.map ω j v) ≤ η) ∧
  (∀ t t' : ℝ≥0, |(t : ℝ) - t'| ≤ s → dist (S07.completedTrunk (T.branch ω) t) (S07.completedTrunk (T.branch ω) t') ≤ η) ∧
  ∀ j, (S07.jumpEnumeration (T.path ω) j).isSome → ∀ u v : ℝ, |u - v| * S07.jumpSize (T.path ω) j ≤ s →
    dist (T.map ω j ((T.disk (T.shift j ω)).label u)) (T.map ω j ((T.disk (T.shift j ω)).label v)) ≤ η

/-- The size (in the plane) which is asked at the number `m`. -/
def rad (m : ℕ) : ℝ := 1 / (64 * ((m : ℝ) + 1))

theorem rad_pos (m : ℕ) : 0 < rad m := by unfold rad; positivity

/-- The first modulus `1/(i+1)`; positive in all cases (it is a modulus for almost every sample). -/
def nodeS (T : TreeSpace Ω) (ω : Ω) (m : ℕ) : ℝ := 1 / ((sInf {i : ℕ | NodeMod T ω (rad m) (1 / ((i : ℝ) + 1))} : ℕ) + 1)

theorem nodeS_pos (T : TreeSpace Ω) (ω : Ω) (m : ℕ) : 0 < nodeS T ω m := by unfold nodeS; positivity

/-- Sets of size `1/(m'+1)` in the disk of the jump `j` have images of size at most `4 rad m = 1/(16 (m+1))`. -/
def Carry (T : TreeSpace Ω) (ω : Ω) (j m m' : ℕ) : Prop :=
  ∀ u ∈ closedBall (0 : ℂ) 1, ∀ v ∈ closedBall (0 : ℂ) 1, dist u v < 1 / ((m' : ℝ) + 1) → dist (T.map ω j u) (T.map ω j v) ≤ 4 * rad m

def carry (T : TreeSpace Ω) (ω : Ω) (j m : ℕ) : ℕ := sInf {m' | Carry T ω j m m'}

variable {T : TreeSpace Ω}

/-- The modulus of the caller at `a ++ b` for the size `1/(m+1)` in the chart of `a`. -/
def mod (Φ : FanSpace T Z) (z : Z) : List ℕ → List ℕ → ℕ → ℝ
  | a, [], m => nodeS T (Φ.node z a) m
  | a, i :: b, m => mod Φ z (a ++ [i]) b (carry T (Φ.node z a) (bySize (Φ.path z a) i) m)

/-- **The moduli** which are used for `FineCoupled`. -/
def modulus (Φ : FanSpace T Z) (z : Z) (a : List ℕ) (m : ℕ) : ℝ := mod Φ z [] a m

theorem mod_pos (Φ : FanSpace T Z) (z : Z) (b : List ℕ) : ∀ a m, 0 < mod Φ z a b m := by
  induction b with
  | nil => exact fun a m => nodeS_pos ..
  | cons i b ih => exact fun a m => ih _ _

/-- The moduli of all nodes are what their names say (true at every regular sample, `P1172.modGood`). -/
def ModGood (Φ : FanSpace T Z) (z : Z) : Prop :=
  (∀ a, (∀ j, RegularDisk (T.disk (T.shift j (Φ.node z a)))) → ∀ m, NodeMod T (Φ.node z a) (rad m) (nodeS T (Φ.node z a) m)) ∧
  ∀ a i m, Carry T (Φ.node z a) (bySize (Φ.path z a) i) m (carry T (Φ.node z a) (bySize (Φ.path z a) i) m)

/-! ## Nearness to one depth, with the estimates in the SAME frame -/

/-- `S48.FanNear` for a birth, with one more property of the same frame. -/
def NearWith (Φ : FanSpace T Z) (Y : Extra Z) (d : ℕ) (ε : ℝ) (x : FanInput) (z : Z) : Prop :=
  ∃ F : Frame x.1, joinedDisk x.1.2 = some F.cap ∧ SpatialNear ε (Φ.cells d z) F (Φ.rooted z []) ∧ CallersNear Φ none d ε x F z ∧ Y d ε x F z

theorem fineAt_mono {C : FineClause} {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {d D : ℕ} {ε δ : ℝ} (hδ : 0 < δ) (h : δ ≤ ε) (hd : d ≤ D)
    {x : FanInput} {F : Frame x.1} {z : Z} (H : FineAt C Φ s D δ x F z) : FineAt C Φ s d ε x F z := by
  have hl : 1 / ε ≤ 1 / δ := one_div_le_one_div_of_le hδ h
  exact fun a ha hi n hn => H a (ha.trans_le hd) (fun i hia => (hi i hia).trans_le hl) n (hn.trans_le hl)

end CriticalFK.P1172
