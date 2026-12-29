import CriticalFK.S44DefsNest
import CriticalFK.S41StatementsSecond
import CriticalFK.S42Statements
import CriticalFK.S07DefsEndpoints

/-! S44, statements 5: packets Q14 (remaining disks) and Q15 (jump disks, lengths) of H05, for ALMOST EVERY split: the cuts (C1), (C2) are
identities of measures over all lengths (every length, almost every label: `ForSplits`). Every split comes in `S44StatementsContacts` (Q17). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44
open S07 hiding Side

/-- For EVERY length `s` and almost every label `u`. Q16 and Q17 use splits of one
fixed length, and these are a null set in the quadrant.
How to prove it: `R` for almost every split, from the cuts of S41; then `forSplits_of_scale` with `Q14_scale` (both in `S44Splits.lean`; P467
proves `Q14_scale`): adding a constant to the field of the disk multiplies the split, and region, chart, time, side and sign stay.
Trap: the CLOCK is not carried over by scaling, since `recoveredClock` counts at `ε = 2^{-n}` only. In `Q15_lengths`, `Q15_path` use the scaling
for the lengths in the trunk time, and only then the law of large numbers, for each split. -/
def ForSplits (R : ℝ × ℝ → Prop) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), R (s * u, s * (1 - u))

/-! ## The tree of surfaces -/

/-- **The two pictures**: `duoLaw` is the mixture `∫ dz (z₁+z₂)^{-2}` of the marked critical disks with an independent field with constant `c`, read in
the chart of `crit`. from: S41.Q3_disk, Q13_transport; `S05.parentChart` and `S41.markMap` differ by a dilation. -/
def Q14_link : Prop := ∀ c : ℝ,
  (∀ z ∈ F04.positiveQuadrant, AEMeasurable (duoOf c) (signedInputLaw z c) ∧ ∀ᵐ w ∂signedInputLaw z c,
    S41.len 2 .right (duoOf c w).1 = ENNReal.ofReal z.1 ∧ S41.len 2 .left (duoOf c w).1 = ENNReal.ofReal z.2) ∧
  ∀ F : Duo → ℝ≥0∞, Measurable F → DuoInvariant F → ∫⁻ x, F x ∂duoLaw =
    ∫⁻ z in F04.positiveQuadrant, ENNReal.ofReal ((z.1 + z.2) ^ (-2 : ℝ)) * ∫⁻ w, F (duoOf c w) ∂signedInputLaw z c

/-- What holds in a bead of level `n` (`n = 0`: the whole surface with the trunk): the line cuts it well, the canonical lists exist, on the old
side there is one disk, on the trunk side infinitely many beads. -/
structure GoodNode (s : Side) (n : ℕ) (v : Node) : Prop where
  cut : S41.GoodCut 2 (v.duo.1, nodeLine s n v.duo.2)
  old : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (S41.Cut.raw (v.duo.1, nodeLine s n v.duo.2)) ∧ Numbered s.opp d
  trunk : n ≠ 0 → ∃ d : CutData,
    d.Of 2 half (walls (sideOf s.opp)) (S41.Cut.raw (v.duo.1, nodeLine s n v.duo.2)) ∧ Numbered s.opp d
  one : n ≠ 0 → ∃! k, (v.piece s s.opp (nodeLine s n v.duo.2) k).isSome
  many : {k | (v.piece (if n = 0 then s else s.opp) s.opp (nodeLine s n v.duo.2) k).isSome}.Infinite
  lens : ∀ t, 0 < S41.len 2 t v.duo.1 ∧ S41.len 2 t v.duo.1 < ⊤

/-- Boundary data of ψ in a bead of level `n ≥ 1`: (left bank, right bank). Odd: 0 on the old side, ∓λ on the trunk side; even: ∓2λ, ∓λ. -/
def beadData (s : Side) (n : ℕ) : Steps :=
  let o := if Even n then s.sign * (2 * S10.heightGap) else 0
  let t := s.sign * S10.heightGap
  S41.heights (s.select o t) (s.select t o)

/-- Mean of `F` over a bead of level `n` with the lengths `(left, right)`: `S41.beadAt 2 3 p` has the total mass `n_3 p`, here it is
normalised. -/
def beadKernel (s : Side) (n : ℕ) (p : ℝ × ℝ) (F : Duo → ℝ≥0∞) : ℝ≥0∞ :=
  (S41.beadAt 2 3 p univ)⁻¹ * ∫⁻ h, ∫⁻ ψ, F (h, ψ) ∂(beadData s n).law ∂S41.beadAt 2 3 p

/-- Lengths (left, right) of the bead `σ`. -/
def beadLens (s : Side) (N : S42.Nest) (σ : List ℕ) : ℝ × ℝ := ((N σ).map fun p => (s.select p.2.1 p.2.2, s.select p.2.2 p.2.1)).getD 0

/-- The nested lengths of both sides up to a level. -/
def lensUpTo (n : ℕ) (x : Duo) : Side → S42.Nest := fun s => (nestLens s x).upToLevel n

/-- **Q14, all levels** (H05, section 3, table): given the lengths up to level `n + 1`, the beads of level `n + 1` and the disks of the levels before are
independent; beads: `D_3` with these lengths and ψ with the data `beadData`; disks: `D_2` with a constant field. Induction over `n`.
from: S41.C1 (level 0), S41.C2 (one line in each bead; the versions of the line are equal in law, `S41.lineLaw_eq`), S41.Q5_line (fields
in the pieces), S41.Q3_disk, Q3_density, Q3_chain, Cut_totals; canonical numbering is a function of the lengths. -/
def Q14_beads : Prop :=
  (∀ᵐ x ∂duoLaw, ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) ∧
  (∀ n, AEMeasurable (lensUpTo n) duoLaw) ∧
  ∀ (n : ℕ) (S S' : Finset (Side × List ℕ)), (∀ j ∈ S, j.2.length = n + 1) → (∀ j ∈ S', j.2 ≠ [] ∧ j.2.length ≤ n) →
    ∀ (F F' : Side × List ℕ → Duo → ℝ≥0∞) (G : (Side → S42.Nest) → ℝ≥0∞), Measurable G →
    (∀ j, Measurable (F j) ∧ DuoInvariant (F j) ∧ Measurable (F' j) ∧ DuoInvariant (F' j)) →
    ∫⁻ x, G (lensUpTo (n + 1) x) * ((∏ j ∈ S, (bead j.1 x j.2).elim 1 fun v => F j v.duo) *
        ∏ j ∈ S', (cell j.1 x j.2).elim 1 fun v => F' j v.duo) ∂duoLaw =
      ∫⁻ x, G (lensUpTo (n + 1) x) *
        ((∏ j ∈ S, (bead j.1 x j.2).elim 1 fun _ => beadKernel j.1 (n + 1) (beadLens j.1 (nestLens j.1 x) j.2) (F j)) *
          ∏ j ∈ S', (cell j.1 x j.2).elim 1 fun _ =>
            cellKernel (cellValue j.1 j.2.length) (cellLens j.1 (nestLens j.1 x) j.2) (F' j)) ∂duoLaw

/-- **Q14, the lengths are a recursive family** in the sense of S42, with the masses of S41, canonical, and the same trunk length on both sides.
from: Q14_beads, `S42.masses_of` (S42Glue), S42.Q10_exist, S42.Q10_D1, S41.Cut_totals. -/
def Q14_family : Prop := ∃ (c : ℝ) (Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))),
  S42.Masses S41.n1 S41.n3 c ∧ S42.IsChainKernel S41.n1 S41.n3 Q ∧ S42.IsBeadKernel S41.n3 B ∧
  S42.Family S41.n1 Q B duoLaw (fun s x => (S41.len 2 (ofSide7 s) x.1).toReal) (fun x => (trunkLen .left x).toReal)
    (fun s x => nestLens (ofSide7 s) x) ∧
  ∀ᵐ x ∂duoLaw, trunkLen .right x = trunkLen .left x ∧ ∀ s, S42.Canonical (nestLens s x)

/-- **Q14, all disks**: given ALL nested lengths the disks of all levels are independent critical disks with these lengths.
from: Q14_beads (`n → ∞`, monotone classes). -/
def Q14_cells : Prop :=
  ∀ (S : Finset (Side × List ℕ)), (∀ j ∈ S, j.2 ≠ []) → ∀ (F : Side × List ℕ → Duo → ℝ≥0∞) (G : (Side → S42.Nest) → ℝ≥0∞),
    Measurable G → (∀ j, Measurable (F j) ∧ DuoInvariant (F j)) →
    ∫⁻ x, G (fun s => nestLens s x) * ∏ j ∈ S, (cell j.1 x j.2).elim 1 (fun v => F j v.duo) ∂duoLaw =
      ∫⁻ x, G (fun s => nestLens s x) * ∏ j ∈ S, (cell j.1 x j.2).elim 1 (fun _ =>
        cellKernel (cellValue j.1 j.2.length) (cellLens j.1 (nestLens j.1 x) j.2) (F j)) ∂duoLaw

/-! ## The disks are the children of the branch -/

/-- **Q15, disks and children**: the disks in the beads of both sides and of all levels are exactly the disks which the branch cuts off (same
domain, side, sign), each once.
from: Q13_meet, Q13_tour, CritMap_exists, Q14_link, Q14_beads (first clause). Fillings of loops met by the trunk = disks of even level: the lines
of S41.Q5_line have the heights 0 | ∓2λ, then ∓2λ | 0, so they stay in the two-valued set (P25 `monotone`), and a loop which touches the
trunk is reached after finitely many levels, since the beads shrink (S42.Q12_pair). -/
def Q15_children : Prop := ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂signedInputLaw z c,
  let x := duoOf c w; let b := branchInField w.1 c w.2
  (∀ s σ, (cell s x σ).isSome → ∃! j, IsChildOf w.1 b s x σ j) ∧
  ∀ j, (b.exploration.offspring j).isSome → ∃! p : Side × List ℕ, IsChildOf w.1 b p.1 x p.2 j

/-- A surface on `ℍ` as a disk of S05 with one root: at 0 or at ∞. -/
def rootedDisk (h : HField) (atZero : Bool) : S05.D :=
  (S04.diskState 2 (chg 2 quantumStrip Complex.exp h), if atZero then -1 else 1)

/-- **Q15, the pinch as root**: a loop is rooted at its first contact (mark 0 of its disk), a component which is cut off at the point of closing
(mark ∞). And the root is a typical point of the boundary: `J` with one mark forgotten is `K`.
from: Q15_children, `S05.incomingPrime` (limit of the incoming trace, P112), S04.U4_1_marking at γ = 2 (S04.L4_4_labels), P101. -/
def Q15_roots : Prop :=
  (∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂signedInputLaw z c, ∀ s σ j v ch,
    let b := branchInField w.1 c w.2
    IsChildOf w.1 b s (duoOf c w) σ j → cell s (duoOf c w) σ = some v → b.exploration.offspring j = some ch →
      ∀ f : S05.D → ℝ≥0∞, S05.RootInvariant 2 f → f ch.disk = f (rootedDisk v.duo.1 (decide (Even σ.length)))) ∧
  ∀ p ∈ F04.positiveQuadrant, ∀ (e : Bool) (f : S05.D → ℝ≥0∞), Measurable f → S05.RootInvariant 2 f →
    ∫⁻ d, f (rootedDisk (S41.markedField 2 d) e) ∂S05.J 2 p = ∫⁻ d, f d ∂S05.K 2 (p.1 + p.2)

/-- **Q15, the length path is the path of the nested lengths**, the clock is `(2/π)` × trunk length, the jump times are the times at which the disks
are found.
from: Q14_family, S42.Q12_pair (law of the pair, `Shrinks`), S42.Q12_read, Q15_children, S41.GoodCut (equal lengths on the two sides of each arc),
Q14_link. The clock of S05 counts positive jumps (`recoveredClock`): by the law of Q12_pair and the law of large numbers for the
Cauchy jumps (P151 at κ = 4) it is `(2/π)` × trunk length. -/
def Q15_lengths : Prop := ∀ c : ℝ, ForSplits fun z => ∀ᵐ w ∂signedInputLaw z c,
  let x := duoOf c w; let b := branchInField w.1 c w.2
  (branchPath b).1 = ENNReal.ofReal (2 / Real.pi * (trunkLen .left x).toReal) ∧
  (∀ s, S42.Fills (nestLens s x) ∧ S42.Shrinks (nestLens s x) ∧ S42.Traces (nestLens s x) (S42.trunkPath (branchPath b) (side7 s))) ∧
  ∀ s σ j ch, IsChildOf w.1 b s x σ j → b.exploration.offspring j = some ch →
    (ch.time : ℝ) = 2 / Real.pi * foundAt (nestLens s x) σ ∧
    ch.perimeter = (cellLens s (nestLens s x) σ).1 + (cellLens s (nestLens s x) σ).2

/-- **Q15, law of the lengths**, almost every split. from: Q15_lengths, S42.Q12_pair, Q14_link; `S07.L5_1`, `S07.L5_5a` (P143) for regularity and polarity. -/
def Q15_path : Prop := ForSplits fun z =>
  (cutLaw z).map (fun p => branchPath (cutReadout 2 p)) = cornerLaw z ∧ ∀ᵐ p ∂cutLaw z, let b := cutReadout 2 p
    CornerRegular (branchPath b) ∧ Polarity (branchPath b) ∧ MatchedJumps b ∧ IntrinsicClock (branchPath b)

/-- **Q15, the marked jump disks**, almost every split. from: Q14_cells, Q15_children, Q15_roots, Q15_lengths, Q15_path. (All tests at one split:
regular conditional laws, `S41.IsLengthKernel`; the disks have a standard Borel space of canonical charts.) -/
def Q15_marked : Prop := ForSplits fun z => FullMarkedLaw (cutLaw z) (cutReadout 2)

/-! ## Remaining disks -/

/-- The first time at which the length of a side is below `u`: there the target at the height `u` of this side is separated. -/
def passTime (a : Bool) (u : ℝ) (e : S05.E) : ℝ≥0 := sInf {t | S05.sideValue (e.lengths.val t) a < u}
/-- The same up to a fixed time `T`. (A record whose path never passes has no finite stopping time: `passTime` is a stopping time up to null
sets only.) -/
def passBefore (a : Bool) (u : ℝ) (T : ℝ≥0) (e : S05.E) : ℝ≥0 := sInf ({t | S05.sideValue (e.lengths.val t) a < u} ∪ Ici T)

/-- **Q14, the remaining disk at a separation time** (H05, step 6). Let `y'` be the point at the height `u`; at `passTime` the trunk separates `y` from `y'`.
In the view of `y'` the disk which is cut off then is ONE piece of the first cut, whose line cuts off a disk of constant value 0 next to its old
side: this is the remaining disk of `y`. So it is a critical disk with two marks, independent of the disks cut off before.
from: Q14_cells and Q15_children for both targets, Q13_fork, S41.C2, S41.Q7_marks (exchange of the marks). -/
def Q14_pass : Prop :=
  (∀ a u T, S05.IsLengthStop (passBefore a u T)) ∧
  ForSplits fun z => ∀ a, ∀ᵐ u ∂volume.restrict (Ioo 0 (S05.sideValue z a)),
    S05.MarkedFactorizationOn 2 (cutLaw z) (fun p => (cutReadout 2 p).exploration) (passTime a u) (S05.lengthStopPast (passTime a u))

/-- **Q14, remaining disks at all times**, almost every split: deterministic times and stopping jumps.
Proof: after `passTime a u` the branch is a branch in the remaining disk with a fresh field, so passages can be repeated; for typical small steps
of `u` these times form a grid of mesh 0; limits from the right (p. 62, last paragraph; P104 `stop` and `Dense` arguments).
from: Q14_pass, Q13_restart, S04.L4_4_joint (continuity of `J` in the lengths), `P104` (`L4_7_stopping_of`, method). -/
def Q14_times : Prop := ForSplits fun z => MarkedPastLaw (cutLaw z) (cutReadout 2)

/-! ## Checks -/

theorem beadData_left_one : beadData .left 1 = S41.heights 0 (-S10.heightGap) := by
  simp [beadData, Side.select, Side.sign]
theorem beadData_left_two : beadData .left 2 = S41.heights (-(2 * S10.heightGap)) (-S10.heightGap) := by
  simp [beadData, Side.select, Side.sign]
theorem beadData_right_one : beadData .right 1 = S41.heights S10.heightGap 0 := by
  simp [beadData, Side.select, Side.sign]
/-- The path which S42 gives for the nested lengths. -/
theorem nest_pair (h : Q14_family) (h12 : S42.Q12_pair) : ∃ V : Duo → CornerPath, ∀ᵐ x ∂duoLaw, ∀ s : S07.Side,
    S42.Fills (nestLens (ofSide7 s) x) ∧ S42.Shrinks (nestLens (ofSide7 s) x) ∧
      S42.Traces (nestLens (ofSide7 s) x) (S42.trunkPath (V x) s) := by
  obtain ⟨c, Q, B, hm, hQ, hB, hF, -⟩ := h
  obtain ⟨V, -, -, hV⟩ := h12 Duo _ _ _ c Q B duoLaw _ _ _ hm hQ hB hF
  exact ⟨V, hV.mono fun x hx s => hx.2.2 s⟩

end CriticalFK.S44
