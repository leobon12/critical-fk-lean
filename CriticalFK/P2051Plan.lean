import CriticalFK.P2051Join
import CriticalFK.P1856Plan

/-! P2051: PLAN of `P1856.Gap7` (two candidates agree at all but few places).

Idea. Two pieces touch only over bases of Tutte triangles. The label of such a base stands on the rim of the older piece, at a position p which the raw block shows (`Rim`), and is
used up at a slot n of a sweep or a terminal disk (`Slot`). What lies behind a slot inside the piece is in the raw block too. So S and S' can differ only in the question which rim place stands at which slot.
The rows leave finitely many LINES n = σ p + w, the same for S and S' (`line_iff`). From the slot n one goes along the slots to the next slot with a triangle behind it (`Anchored`): this triangle is drawn at
nearly the same place in S and S'; then back along the slots of S'. So S' fills the slot n with a place which is drawn near the one of S (`Twins.fill`, `chain`). If it is another place, then IN S two lines
give two places which are near on one loop (`Twins.fill_or`), and this is rare in S. So all typical properties below speak of the actual scene alone.

Proved: the walk along the slots (`P2051Chain`), the comparison (`P2051Fill`), the counting (`P2051Count.few`), the rows (`P2051Rows`: same data give the same lines, their number, slots lie on lines), the choice of the
constants (`P2051Join.window_of`). Open: the eight pieces below. They do not use each other's proofs. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

/-- The block of the case has no doubled piece. -/
def PlainCase (C : Case) : Prop := (C.c.groups.getD C.b.val []).Nodup

/-- TERMINAL DISKS ARE RIGID. Afterwards: the row `.terminal` and `flat` give the same filling D in both scenes (`term_of`, `term_back`, `row_same` in `P2051Rows`; `actualBlockAtom` at `terminals`), and flags, their halves, rim labels and
gluing are read from `S03` darts of the representative of D alone: `EmbeddedDisk.sides`, `S03.boundaryDart`, `P1291Resume` (`rerootAt_root`, `pointed_root`), `P1118Pieces`, `P1619Disk`. The colour is in `blockKinds`
(`addressBlue`; `P595.mosaic_blue`). A terminal has no rim, so the clause `rim` is empty; `glue` are the tree edges of the disk. No exceptions are needed in `inner`. -/
def Gap1 : Prop := Base → ∃ N : ℕ → ℕ, ∀ S S' : Scene, S.Fit → S'.Fit → S.data = S'.data → Plain S → Plain S' → ∀ k a t,
  request S k = some (.terminal a t) → LocalRigid S S' (N S.data.1) k

/-- RINGS AND SWEEPS ARE RIGID. Every piece which is no terminal disk. Fresh pieces and bridges have no flags (`crossedFlag` of a base side is none) and no rim. A ring or a slice of a ring is given by its number of outer bases, its runs
(`actualChunkRuns`, in `flat`) and its side (`Sided`: `runWord` puts the outer base first or last in its run): `RingPanel.sides`, `interface`; the clause `rim` holds for ALL bases of the slice, also for the one at the root. A sweep is given by its raw word: steps with
runs and fillings (`eventDecoration`); its slots, its new slots at the end and what lies behind them follow by induction along the word (`PeelState`, `SlotFrame`, `freshSides`). Exceptions in `inner`: the ends of slices and the root base, at most 8 for each piece. Tools: `P1619Shape`
(`face_shape`, `central_shape`, `panel_shape`), `P1619Pieces`, `P1619Block`, `P1618Panel`, `P1618Port`, `P1312Step`, `P1343Ring`. -/
def Gap2 : Prop := Base → ∃ N : ℕ → ℕ, ∀ S S' : Scene, S.Fit → S'.Fit → S.data = S'.data → Plain S → Plain S' → Sided S S' → ∀ k,
  (∀ a t, request S k ≠ some (.terminal a t)) → LocalRigid S S' (N S.data.1) k

/-- RIMS AND SLOTS OF ONE SCENE. Finite, no limit. `Facts`: labels on a rim are distinct (`P656.sideNumber_injective`, `P1480`), the slots of a sweep are used up from the active one outwards (`P866Heights`, `P1804Kept`), a contact of two pieces goes over a base whose label
is on a rim, except at the ends of slices (`P656Boundary`, `P2051Chain.label_cases`), and behind a slot lies a triangle of the piece or the other side of a tree edge, whose label is at a slot too. `Held`: pieces are disjoint (`PiecesDisjoint`, `P1619Block.Scene.owned`), a protected set is covered, every
label which is used up near Z stands on an output port of a piece of the block (its triangle belongs to an older piece, and this comes near Z), and the rim of a terminal disk is left side, target, right side backwards (`MosaicPiece.inputs`, `rerootAt`). `P1684Use`, `P1804`.
N: twice the number of pieces and 8 for each piece; it is a function of `S.data.1`, since `blockKinds` is (`P1856.sameLocal_of_number`). -/
def Gap3 : Prop := Base → ∃ N : ℕ → ℕ, ∀ S : Scene, S.Fit → Plain S → Facts S (N S.data.1) ∧ Held S

/-- RIMS LIE ON LARGE LOOPS. At most ε P places of the rims near Z belong to loops with at most δ P flags. A rim place of a sweep was made by a ring step and is still there at the end of the sweep; the heights at which jumps smaller than δ make the frontier have small total length:
in the limit the excursions above the running infimum fill the heights (`P456Fill.Cov`), so finitely many large jumps cover them up to ε, and `S12.L7_2_joint_repaired` carries this to large sizes. A slice of a ring which is a piece of its own belongs to a jump above a fixed cutoff, the central ring to the marked loop.
Number of pieces: fixed by the code. -/
def Gap4 : Prop := Base → P1856.Gap6 → ∀ C : Case, PlainCase C → ∀ Z, IsCompact Z → ∀ ε : ℝ, 0 < ε → ∀ (bound : ℕ) (θ : ℝ≥0∞), θ ≠ 0 →
  ∃ δ : ℝ, 0 < δ ∧ Likely C Z bound θ (LargeRims Z ε δ)

/-- NEAR IN THE SPHERE IS NEAR ON ONE LOOP. Two flags on loops with more than δ P flags, drawn within κ of each other, lie on the same loop, at distance at most β P along it. In the limit there are finitely many loops of length ≥ δ, they are simple and disjoint
(`S02.CLE4SphereLaw`, `SpatialComparison`), and their parametrization by length does not halt and does not come back (`P1856.Gap5`, that is `RingsApart`, for each ring; every large loop is the ring of an address: `P1163Defs`, `S12.L7_2_encoding_repaired`). If the claim failed for κ → 0 along sizes
j → ∞, a limit of the pairs of places would be a common point of two loops or a double point of one. The chart g and the map `Case.move` are fixed homeomorphisms (`Case.drawing`), so uniformly continuous. -/
def Gap5 : Prop := Base → P1856.Gap5 → ∀ C : Case, PlainCase C → ∀ Z, IsCompact Z → ∀ δ β : ℝ, 0 < δ → 0 < β → ∀ (bound : ℕ) (θ : ℝ≥0∞), θ ≠ 0 →
  ∃ κ : ℝ, 0 < κ ∧ Likely C Z bound θ (NearOnLoop Z δ β κ)

/-- TWO LINES TO ONE PIECE. At most ε P slots n are given by two different lines to two places which are near on one loop. The new slots which one ring leaves on a frontier are contiguous, so places of one rim which are near on their loop are near on the rim, or at the two ends of a ring. Same rim, same direction: the positions differ by w - w'; two different
rows of one pair of ports differ by at least ρ P with high probability (r - n, where r places were taken off and n new ones put in between: lengths of the limit, not equal almost surely: `S12.L7_2_joint_repaired`, atomless laws as in `P1629Spread`, `P1684Row`), so only the ends are left. Opposite directions: p - p' changes by 2 with n, so few n. Different rims: the outer and the inner side
of a ring never feed one piece, and slices of one ring meet at their ends only. Number of lines: `lines_le`. -/
def Gap6 : Prop := Base → ∀ C : Case, PlainCase C → ∀ Z, IsCompact Z → ∀ ε : ℝ, 0 < ε → ∀ (bound : ℕ) (θ : ℝ≥0∞), θ ≠ 0 →
  ∃ β : ℝ, 0 < β ∧ Likely C Z bound θ (LinesApart Z ε β)

/-- RIMS ARE FINE. (a) Places of one rim at distance at most ρ P are drawn within κ: for a ring `RingMesh` with `SliceBalance`; for a sweep the rim is a part of the boundary of its last disk, consecutive slots have a common corner, and what the later steps cut off between two such places is a disk with a short boundary (`SweepMesh`, `EndMesh`, `S12.L7_2_mesh_exact`).
(b) All but ε P rim places near Z are used up in the block at slots which have a slot with a triangle of the same piece behind it within ρ P: near Z every piece which could use up the label is in the block (`Scene.Covers`); a stretch of ρ P slots without a triangle behind would be a tree part of a disk or of a sweep of this length, and the tree parts have length o(P) (density of the
slots with a triangle: `P456Fill`, `P1480Word`, exchangeable runs of `S12`). Bridges and slices use up at most four labels each. The two halves are independent. -/
def Gap7 : Prop := Base → ∀ C : Case, PlainCase C → ∀ Z, IsCompact Z → ∀ (bound : ℕ) (θ : ℝ≥0∞), θ ≠ 0 →
  (∀ κ : ℝ, 0 < κ → ∃ ρ : ℝ, 0 < ρ ∧ Likely C Z bound θ (PortMesh Z κ ρ)) ∧
  ∀ ε ρ : ℝ, 0 < ε → 0 < ρ → Likely C Z bound θ (ShortTrees Z ε ρ)

/-- STRANGE CODES. From scenes without doubled pieces and with rings on equal sides to all scenes. (a) SIDES: if the realizations of C.c have mass at arbitrarily large sizes, then the first slices of its rings are wide, and the code fixes the side of every ring and bridge (`P1800Side.ring_side`, `bridge_side`, `outer_of`; the pieces of a code cover the whole map, so the piece after a
ring exists); so `P1856.tables` has one element for (C.c,C.b) in the entries `FoundRight`, and S' has the same `tables` (`P1856.sameLocal_of_number`). Else the mass is small and nothing is to do. (b) DOUBLED PIECES (a number twice in one group; no chart of the project has this): `rows` do not change when a group is replaced by its `dedup`, so the code stays separable and realized;
if S and S' have the doubles at the same numbers, use the hypothesis for the new code. If not, two different sweeps, rings or disks of S are drawn within 4 η of each other near Z₁ for matching numbers, which for η → 0 is impossible for all but few places. TEST FIRST. -/
def Gap8 : Prop := Base → P1856.Gap5 → P1856.Gap6 → (∀ C : Case, PlainWindow C) → ∀ C : Case, C.Window

/-- **`P1856.Gap7` from the eight pieces.** -/
theorem Gap7_plan (h1 : CriticalFK.P2051.Gap1) (h2 : CriticalFK.P2051.Gap2) (h3 : CriticalFK.P2051.Gap3) (h4 : CriticalFK.P2051.Gap4)
    (h5 : CriticalFK.P2051.Gap5) (h6 : CriticalFK.P2051.Gap6) (h7 : CriticalFK.P2051.Gap7) (h8 : CriticalFK.P2051.Gap8) : CriticalFK.P1856.Gap7 := by
  intro hB g5 g6
  refine h8 hB g5 g6 fun C => ?_
  by_cases hC : PlainCase C
  · refine window_of C ?_ (h3 hB) (h4 hB g6 C hC) (h5 hB g5 C hC) (h6 hB C hC) (fun Z hZ κ hκ bound θ hθ => (h7 hB C hC Z hZ bound θ hθ).1 κ hκ)
      fun Z hZ ε ρ hε hρ bound θ hθ => (h7 hB C hC Z hZ bound θ hθ).2 ε ρ hε hρ
    obtain ⟨N₁, h1⟩ := h1 hB
    obtain ⟨N₂, h2⟩ := h2 hB
    refine ⟨fun n => N₁ n + N₂ n, fun S S' hF hF' hd hP hP' hs k => ?_⟩
    by_cases hk : ∃ a t, request S k = some (.terminal a t)
    · obtain ⟨a, t, hk⟩ := hk
      exact (h1 S S' hF hF' hd hP hP' k a t hk).mono (Nat.le_add_right _ _)
    · push Not at hk
      exact (h2 S S' hF hF' hd hP hP' hs k hk).mono (Nat.le_add_left _ _)
  · intro Z₁ Z _ ε _ bound θ _
    refine ⟨1, one_pos, Eventually.of_forall fun j => ?_⟩
    have : {s | s ∈ C.Protects Z ∧ ∃ (Λ : List Entry) (S' : Scene), (C.scene j s).Certified 1 Z Λ (C.scene j s).data ∧
        S'.Certified 1 Z Λ (C.scene j s).data ∧ ¬ (Plain (C.scene j s) → Plain S' → Sided (C.scene j s) S' → (C.scene j s).Few S' ε Z₁)} = ∅ := by
      ext s
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, Λ, S', -, -, h⟩
      exact h fun h => absurd h hC
    rw [this, measure_empty]
    exact zero_le

end CriticalFK.P2051
#print axioms CriticalFK.P2051.Gap7_plan
