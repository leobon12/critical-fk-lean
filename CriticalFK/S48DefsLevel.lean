import CriticalFK.S48DefsNear
import CriticalFK.S09DefsOccurrences

/-! S48: one level of the exploration on ONE good sample: a sequence of finite disks whose first exploration
converges to that of the sample `ω`, and comparison maps for it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

/-- Finite disks with their first explorations; `step j n` is the step of the `n`-th disk which belongs to
the jump number `j` of the limit. Data only. -/
structure LevelData where
  x : ℕ → FDisk
  split : ℕ → S08.SideLengths
  word : ℕ → List F14.Step
  pieces : ∀ n, List (Piece (x n).1)
  step : ℕ → ℕ → ℕ

def LevelData.size (L : LevelData) (n : ℕ) : ℕ := (L.x n).1.1

/-- The finite disk which belongs to the jump number `j`. -/
def LevelData.child (L : LevelData) (j n : ℕ) : FDisk := kid (L.x n) (L.pieces n) (L.step j n)

def LevelData.sub (L : LevelData) (r : ℕ → ℕ) : LevelData :=
  ⟨L.x ∘ r, L.split ∘ r, L.word ∘ r, fun n => L.pieces (r n), fun j => L.step j ∘ r⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- Convergence of the first exploration to that of `ω`. -/
def Level (T : TreeSpace Ω) (ω : Ω) (L : LevelData) : Prop :=
  Tendsto L.size atTop atTop ∧
  (∀ n, Explores (L.x n) (L.split n) (L.word n) (L.pieces n)) ∧
  S08.MarkedPreterminal (fun n => (L.size n : ℝ)) L.split (fun n => asSequence (L.word n)) (T.path ω) ∧
  StepGeometry (T.step ω) ∧ (∀ j, RegularDisk (T.disk (T.shift j ω))) ∧
  (∀ j c, T.piece ω j = some c → ∀ ε > 0, ∀ᶠ n in atTop, ∃ a, S07.toBool a = c.side ∧
    JumpNear ε (L.size n) (L.split n) (L.word n) (L.step j n) (T.path ω) c.time a) ∧
  ∀ ε > 0, ∀ᶠ n in atTop, PathNear ε (L.size n) (L.split n) (L.word n) (T.path ω)

/-- All pieces which do not belong to a jump of size at least `ε` are small (survivor included). -/
def LateSmall (T : TreeSpace Ω) (ω : Ω) (L : LevelData) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ i P, (L.pieces n)[i]? = some P →
    (∀ j c, T.piece ω j = some c → ε ≤ c.perimeter → L.step j n ≠ i) → (P.filling.1 : ℝ) / L.size n < 2 * ε

/-- The word as a readout of `S09`; the other coordinates are not used by `S09.Proposes`. -/
def wordReadout (w : List F14.Step) : S09.OccurrenceReadout :=
  ⟨asSequence w, fun _ => ⟨⟨0, 0⟩, [], fun _ => none⟩, fun _ => ⟨0, S03.pointDisk⟩, fun _ _ => 0⟩

/-- The occurrences `o n` after `i n` steps converge to a state and a height with the limit label `z`. -/
def Proposed (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (i : ℕ → ℕ) (o : ℕ → F14.Occurrence) (z : ℂ) : Prop :=
  S09.Proposes L.split (fun n => (L.size n : ℝ)) (fun n => wordReadout (L.word n)) (T.branch ω) i o z

/-- Lemma 5.14 for the vertices of the disks themselves, along every subsequence. -/
def Consistent (T : TreeSpace Ω) (ω : Ω) (L : LevelData) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → let M := L.sub r
    (∀ i j o q (a a' : ∀ n, S03.DiskDart (M.x n).1.2) z z',
      Proposed T ω M i o z → Proposed T ω M j q z' →
      (∀ᶠ n in atTop, OccAt (M.x n) (M.split n) (M.word n) (i n) (o n) (a n) ∧
        OccAt (M.x n) (M.split n) (M.word n) (j n) (q n) (a' n) ∧
        dartVertex _ (a n) = dartVertex _ (a' n)) → z = z') ∧
    ∀ i o (a : ∀ n, S03.DiskDart (M.x n).1.2) z, Proposed T ω M i o z →
      (∀ᶠ n in atTop, OccAt (M.x n) (M.split n) (M.word n) (i n) (o n) (a n)) →
      (∀ H : ℝ≥0, (H : ℝ≥0∞) < (T.path ω).1 → ∀ᶠ n in atTop, ∃ o' a',
        OccAt (M.x n) (M.split n) (M.word n) ⌊(H : ℝ) * F05.peelingTime (M.size n)⌋₊ o' a' ∧
        dartVertex _ a' = dartVertex _ (a n)) →
      z = (T.branch ω).parent.chart (T.branch ω).parent.target

/-- A point of the sphere as a complex number (0 for infinity). -/
def plane (z : ST3.Sphere) : ℂ := z.elim 0 id

/-- The flag `t'` of the parent is the flag `t` of the piece `P`: both are the same crossed dart. -/
def SameFlag {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (P : Piece D)
    (J' : I01.JoinedDisk P.filling.1 P.filling.2) (t : ST1.Flag (ST4.size J'.index))
    (t' : ST1.Flag (ST4.size J.index)) : Prop :=
  ∃ a, J'.darts (.inl t) = .inl (.inl a) ∧ J.darts (.inl t') = .inl (.inl (P.dart a))

/-- The initial vertex of a dart of the disk, on the capped sphere. -/
def origin {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2) (a : S03.DiskDart D.2) : Cap J :=
  I01.sideOrigin (ST1.representative J.sample.1) (J.darts.symm (.inl (.inl a)))

/-- Frames for all pieces of positive perimeter. A frame has positive perimeter (last clause of `JoinedDisk.Exact`), and
pieces of perimeter 0 occur (`j = 0` in (5.1), p. 72): they have no disk darts (P492). -/
abbrev ChildFrames (L : LevelData) :=
  ∀ (n i : ℕ) (P : Piece (L.x n).1), (L.pieces n)[i]? = some P → 0 < P.filling.1 → Frame P.filling

/-- Coordinates are `(lambda_e, lambda_f)`. -/
def swapCorners (p : ST1.Triangle) : ST1.Triangle :=
  if h : (2 : ℝ) / 3 ≤ 1 - p.val.1 - p.val.2 then
    ⟨(2 * p.val.1, 1 - 2 * p.val.1 - 2 * p.val.2), by
      obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := p
      change 0 ≤ 2 * x ∧ 0 ≤ 1 - 2 * x - 2 * y ∧
        2 * x + (1 - 2 * x - 2 * y) ≤ 1
      dsimp at h
      constructor; · linarith
      constructor <;> linarith⟩
  else if h' : (1 : ℝ) / 3 ≤ p.val.2 then
    ⟨(p.val.1 / 2, (1 - p.val.1 - p.val.2) / 2), by
      obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := p
      change 0 ≤ x / 2 ∧ 0 ≤ (1 - x - y) / 2 ∧ x / 2 + (1 - x - y) / 2 ≤ 1
      constructor; · linarith
      constructor <;> linarith⟩
  else
    ⟨((1 + p.val.1 - 3 * p.val.2) / 2, (1 - p.val.1 - p.val.2) / 2), by
      obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := p
      change 0 ≤ (1 + x - 3 * y) / 2 ∧ 0 ≤ (1 - x - y) / 2 ∧
        (1 + x - 3 * y) / 2 + (1 - x - y) / 2 ≤ 1
      dsimp at h h'
      constructor; · linarith
      constructor <;> linarith⟩

lemma swapCorners_involutive : Function.Involutive swapCorners := by
  rintro ⟨⟨x, y⟩, hx, hy, hxy⟩
  apply Subtype.ext
  simp only [swapCorners]
  split_ifs <;> apply Prod.ext <;> dsimp at * <;> linarith

lemma swapCorners_coords (p : ST1.Triangle) :
    (swapCorners p).val =
      (1 - min (2 * p.val.2) ((1 + p.val.2) / 2) -
          max ((1 - p.val.1 - p.val.2) / 2) (1 - 2 * p.val.1 - 2 * p.val.2),
        max ((1 - p.val.1 - p.val.2) / 2) (1 - 2 * p.val.1 - 2 * p.val.2)) := by
  obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := p
  simp only [swapCorners]
  split_ifs <;> simp only [min_def, max_def] <;> split_ifs <;>
    apply Prod.ext <;> dsimp at * <;> linarith

lemma swapCorners_continuous : Continuous swapCorners := by
  apply continuous_induced_rng.mpr
  have heq : (fun p : ST1.Triangle => (swapCorners p).val) =
      fun p => (1 - min (2 * p.val.2) ((1 + p.val.2) / 2) -
          max ((1 - p.val.1 - p.val.2) / 2) (1 - 2 * p.val.1 - 2 * p.val.2),
        max ((1 - p.val.1 - p.val.2) / 2) (1 - 2 * p.val.1 - 2 * p.val.2)) :=
    funext swapCorners_coords
  change Continuous (fun p => (swapCorners p).val)
  rw [heq]
  fun_prop

def swapCornersHomeomorph : ST1.Triangle ≃ₜ ST1.Triangle :=
  ⟨⟨swapCorners, swapCorners, swapCorners_involutive, swapCorners_involutive⟩,
    swapCorners_continuous, swapCorners_continuous⟩

lemma swapCorners_corner_zero : swapCorners (ST1.triangleCorner 0) = ST1.triangleCorner 2 := by
  apply Subtype.ext
  norm_num [swapCorners, ST1.triangleCorner]

lemma swapCorners_corner_one : swapCorners (ST1.triangleCorner 1) = ST1.triangleCorner 1 := by
  apply Subtype.ext
  norm_num [swapCorners, ST1.triangleCorner]

lemma swapCorners_corner_two : swapCorners (ST1.triangleCorner 2) = ST1.triangleCorner 0 := by
  rw [← swapCorners_corner_zero, swapCorners_involutive]

lemma swapCorners_edges (p : ST1.Triangle) :
    ((swapCorners p).val.1 = 0 ↔ p.val.1 = 0) ∧
    ((swapCorners p).val.2 = 0 ↔ 1 - p.val.1 - p.val.2 = 0) ∧
    (1 - (swapCorners p).val.1 - (swapCorners p).val.2 = 0 ↔ p.val.2 = 0) := by
  obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := p
  simp only [swapCorners]
  split_ifs <;> dsimp at * <;> (repeat' constructor) <;> intro h <;> linarith

lemma swapCorners_segment {m n : ℕ+} {A : Finset (ST1.Edge m)} {B : Finset (ST1.Edge n)}
    (t : ST1.Flag m) (u : ST1.Flag n) (h : (t.1.1 ∈ A) ↔ (u.1.1 ∉ B))
    (s : unitInterval) :
    swapCorners (ST1.segmentPoint A t s) = ST1.segmentPoint B u s := by
  apply Subtype.ext
  have hs0 := s.property.1
  have hs1 := s.property.2
  by_cases ht : t.1.1 ∈ A
  · have hu := h.mp ht
    simp only [ST1.segmentPoint, ite_eq_left ht, ite_eq_right hu, swapCorners]
    split_ifs <;> apply Prod.ext <;> dsimp at * <;> linarith
  · have hu : u.1.1 ∈ B := by tauto
    simp only [ST1.segmentPoint, ite_eq_right ht, ite_eq_left hu, swapCorners]
    split_ifs <;> apply Prod.ext <;> dsimp at * <;> linarith

/-- The point `p` of the flag `t`, seen in the same flag `t'` of another map. If the bits differ, then the colours are
exchanged (the piece lies inside a ring), and `v`, `f` change places (P489, P490). -/
def samePoint {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) (p : ST1.Triangle) : ST1.Triangle :=
  if t.2 = t'.2 then p else swapCorners p

/-- `G` agrees on the piece of every jump `j` with the closure map of `j` after the frame of the piece. -/
def ChildAgree (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2)
    (F : ChildFrames L) (G : ∀ n, Cap (J n) → ℂ) : Prop :=
  ∀ j, (T.piece ω j).isSome → ∀ ε > 0, ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
    (∀ t t', SameFlag (J n) P (F n _ P h hp).cap t t' → ∀ p,
      dist (G n (spot (J n) t' (samePoint t t' p)))
        (T.map ω j (plane ((F n _ P h hp).place (spot (F n _ P h hp).cap t p)))) < ε) ∧
    ∀ a, dist (G n (origin (J n) (P.dart a))) (T.map ω j (plane ((F n _ P h hp).place (origin _ a)))) < ε

/-- **Comparison maps for one level** (S1 of the plan): continuous maps of the closed sides into the closed disc. The
last four clauses: small flags outside of the pieces of the jumps, limit labels at the vertices of the
frontiers, all vertices of late frontiers near the target (repair R1 of H07: without it a thin late strip may be
mapped anywhere), small images of all pieces except finitely many (the last survivor included). -/
def IsLevelMap (T : TreeSpace Ω) (ω : Ω) (L : LevelData) (J : ∀ n, I01.JoinedDisk (L.x n).1.1 (L.x n).1.2)
    (F : ChildFrames L) (G : ∀ n, Cap (J n) → ℂ) : Prop :=
  (∀ n, ContinuousOn (G n) (capSide (J n)) ∧ MapsTo (G n) (capSide (J n)) (Metric.closedBall 0 1)) ∧
  (∀ ε > 0, ∀ᶠ n in atTop, ∀ i s t, ringFlag (J n) i s = some t → ∀ p, spot (J n) t p ∈ capSide (J n) →
    dist (G n (spot (J n) t p)) ((T.disk ω).label (i / L.size n)) < ε) ∧
  ChildAgree T ω L J F G ∧
  (∀ ε > 0, ∀ᶠ n in atTop, ∀ t', (∀ p q, spot (J n) t' p ∈ capSide (J n) → spot (J n) t' q ∈ capSide (J n) →
      dist (G n (spot (J n) t' p)) (G n (spot (J n) t' q)) < ε) ∨
    ∃ j, (T.piece ω j).isSome ∧ ∃ P, ∃ h : (L.pieces n)[L.step j n]? = some P,
      ∃ hp : 0 < P.filling.1, ∃ t, SameFlag (J n) P (F n _ P h hp).cap t t') ∧
  (∀ r : ℕ → ℕ, StrictMono r → ∀ i o (a : ∀ n, S03.DiskDart (L.x (r n)).1.2) z,
    Proposed T ω (L.sub r) i o z →
    (∀ᶠ n in atTop, OccAt (L.x (r n)) (L.split (r n)) (L.word (r n)) (i n) (o n) (a n)) →
    Tendsto (fun n => G (r n) (origin (J (r n)) (a n))) atTop (𝓝 z)) ∧
  (∀ ε > 0, ∃ H : ℝ≥0, (H : ℝ≥0∞) < (T.path ω).1 ∧ ∀ᶠ n in atTop, ∀ (i : ℕ) o a,
    (H : ℝ) * F05.peelingTime (L.size n) ≤ i → OccAt (L.x n) (L.split n) (L.word n) i o a →
    dist (G n (origin (J n) a)) ((T.branch ω).parent.chart (T.branch ω).parent.target) < ε) ∧
  ∀ ε > 0, ∃ N, ∀ᶠ n in atTop, ∀ i P, (L.pieces n)[i]? = some P →
    (∀ j < N, (T.piece ω j).isSome → L.step j n ≠ i) →
    ∀ a a', ∀ u ∈ dartCell (J n) (P.dart a), ∀ u' ∈ dartCell (J n) (P.dart a'), dist (G n u) (G n u') < ε

/-- Uniform lifts and dense images on the closed sides (page 78, (5.2)). -/
def SideLifts {D : ℕ → S08.Filling} (J : ∀ n, I01.JoinedDisk (D n).1 (D n).2) (G : ∀ n, Cap (J n) → ℂ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ u ∈ capSide (J n), ∀ u' ∈ capSide (J n), dist (G n u) (G n u') < δ →
    ∃ p : Path u u', ∀ t, p t ∈ capSide (J n) ∧ dist (G n (p t)) (G n u) < ε) ∧
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∃ u ∈ capSide (J n), dist (G n u) z < ε

/-- The unresolved sets of the pieces, seen in the parent. -/
def liftFamily (T : TreeSpace Ω) (ω : Ω) (𝒦 : ℕ → Set (Set ℂ)) : Set (Set ℂ) :=
  {K | ∃ n, (T.piece ω n).isSome ∧ ∃ K' ∈ 𝒦 n, K = T.map ω n '' K'}

theorem cells_succ (T : TreeSpace Ω) (ω : Ω) (d : ℕ) :
    cells T (d + 1) ω = liftFamily T ω (fun n => cells T d (T.shift n ω)) := rfl

theorem liftFamily_empty (T : TreeSpace Ω) (ω : Ω) : liftFamily T ω (fun _ => ∅) = ∅ := by
  ext K; simp [liftFamily]

/-- A sequence of couplings of one step in which one piece is left open: everything else is a function of `Out`. The
functions `fill n o` put a finite disk of perimeter `per n o` (with its tape) into the hole, `tree o` a sample. -/
structure OpenStep (Ω : Type) where
  Out : Type
  space : MeasurableSpace Out
  law : @Measure Out space
  per : ℕ → Out → ℕ
  fill : ℕ → Out → FDisk → FDisk
  tree : Out → Ω → Ω
attribute [instance] OpenStep.space

/-- The laws are right when the hole is filled with an independent disk; if `pick` chooses the jump `j`, then for
EVERY filling the piece of `j` is the filling, and the pieces of all other jumps are near to depth `d`. `Out` is
standard Borel, so that the almost sure clause can be pushed forward (`P192.ae_map_push`). -/
def OpenStep.Valid (O : OpenStep Ω) (T : TreeSpace Ω) (d : ℕ) (pick : S07.CornerPath → Option ℕ) (k : ℕ → ℕ) : Prop :=
  StandardBorelSpace O.Out ∧ IsProbabilityMeasure O.law ∧ (∀ n, Measurable (O.per n)) ∧ (∀ n, Measurable (Function.uncurry (O.fill n))) ∧
  Measurable (Function.uncurry O.tree) ∧
  (∀ n, (O.law.bind fun o => (finiteLaw (O.per n o)).map (O.fill n o)) = finiteLaw (k n)) ∧
  (O.law.prod T.law).map (Function.uncurry O.tree) = T.law ∧
  ∀ᵐ z ∂O.law.prod T.law, ∀ C : ℕ → FDisk, (∀ n, (C n).1.1 = O.per n z.1) →
    ∃ L : LevelData, (∀ n, L.x n = O.fill n z.1 (C n)) ∧ Level T (O.tree z.1 z.2) L ∧
      LateSmall T (O.tree z.1 z.2) L ∧ ∀ j, (T.piece (O.tree z.1 z.2) j).isSome →
        if pick (T.path (O.tree z.1 z.2)) = some j then
          T.shift j (O.tree z.1 z.2) = z.2 ∧ ∀ᶠ n in atTop, L.child j n = C n
        else ∀ ε > 0, ∀ᶠ n in atTop, Near T d ε (L.child j n) (T.shift j (O.tree z.1 z.2))

/-- The open-step construction retains resolved child couplings when supplied
with FullNear. The selected filling remains arbitrary; no reservoir conclusion
or outside-area estimate is assumed here (P493). -/
def OpenStep.Resolved (O : OpenStep Ω) (T : TreeSpace Ω)
    (d : ℕ) (pick : S07.CornerPath → Option ℕ) : Prop :=
  ∀ᵐ z ∂O.law.prod T.law, ∀ C : ℕ → FDisk,
    (∀ n, (C n).1.1 = O.per n z.1) →
    ∃ L : LevelData, (∀ n, L.x n = O.fill n z.1 (C n)) ∧
      Level T (O.tree z.1 z.2) L ∧ LateSmall T (O.tree z.1 z.2) L ∧
      ∀ j, (T.piece (O.tree z.1 z.2) j).isSome →
        if pick (T.path (O.tree z.1 z.2)) = some j then
          T.shift j (O.tree z.1 z.2) = z.2 ∧
            ∀ᶠ n in atTop, L.child j n = C n
        else ∀ ε > 0, ∀ᶠ n in atTop,
          FullNear T d ε (L.child j n) (T.shift j (O.tree z.1 z.2))

/-- Convergence of the first exploration passes to subsequences. -/
theorem Level.steps {T : TreeSpace Ω} {ω : Ω} {L : LevelData} (h : Level T ω L) {j : ℕ}
    {c : S05.PinchDisk S05.D} (hc : T.piece ω j = some c) :
    ∀ᶠ n in atTop, L.step j n < (L.word n).length := by
  obtain ⟨-, -, -, -, -, h, -⟩ := h
  filter_upwards [h j c hc 1 one_pos] with n hn
  obtain ⟨a, -, s, d, hs, -⟩ := hn
  exact (List.getElem?_eq_some_iff.1 hs).1

end CriticalFK.S48
