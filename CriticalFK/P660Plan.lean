import CriticalFK.P660Moduli
import CriticalFK.P660Fill
import CriticalFK.P661Clauses
import CriticalFK.P661Nodes
import CriticalFK.P1311Supply

/-! P660, plan of `S48.PairPlacement`. Proved: everything before `PairSpatialEstimates` (`P660.Placement_of`), `PrimaryCellsFill`, and the passage of all
estimates from the frames of the two disks to the glued sphere. Eight independent gaps are left: three about ONE disk (1 to 3), two about the darts of
one cut sphere (4, 5), one about the ring words (6), two about convergent sequences at one sample (7, 8). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P660
open S48 I01

/-- What is known at one sample of the glued sphere, for the limit coordinates `L` (tree and cells). -/
def Seen {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (P : ℕ → ℝ) (x : ℕ → PalmSample) (q : ℝ × (Bool → Z))
    (e : Bool → S08.SphereClosureMap) (H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere) (L : PrimaryLimit) : Prop :=
  (∀ j, 0 < P j) ∧ Tendsto P atTop atTop ∧ 0 < q.1 ∧ Welded Φ q e ∧ PlacedAt Φ P x q e H ∧
  (∀ a, Tendsto (fun j => finitePrimary (x j) (P j) (pairAreaUnit (P j)) a) atTop (𝓝 (L.tree a))) ∧
  ∀ side a, L.cell (sideAddress side a) = S08.closureExtension (e side) '' (Φ.view (q.2 side) a '' closedBall 0 1)

/-- **Rings in one disk.** The coupling of one critical disk with its fan can be chosen such that in the same frame also the rings of all steps of all
callers have a modulus: a slice with few outer bases is small. Idea: the ring of a large face step surrounds a child of the fan, and its bases sit at the
boundary labels of that child (`PieceGeometry`, clause of the labels; `T.map` is continuous up to the circle), so the finite ring is uniformly near the
closed curve `label` of the child when `BoundaryNear` is kept for the capped child too (`P490.LevelLifts_of`, `P491.LevelNear_of` treat one level of
cells with frames; CapSphere). The statement counts the OUTER bases (`runs.length`, on the side of the survivor), the labels belong to the inner ones (`runs.sum`, the child): `S03.U3_ringConcentration` (= `P660.ring_conc`) compares the two along the ring. Rings of small steps lie in small sets. `s z a n` is half of the modulus of the limit curves of `z`. `FanFull` alone does not
give this: it controls the traces of the loops, not the places of the bases along them. -/
def Gap1 : Prop := S48.FanTheorem → FineCoupled RingFine

/-- **Sweeps in one disk** (the trunk; P5.16, p. 79 to 82, and L5.11). The coupling can be chosen such that in addition a short run of steps without a large
jump takes off a small set. Idea: the limit trunk of a node is a continuous curve on its closed life interval (`S07.CompletedSimpleTrunk` in `StepGeometry`) and
only finitely many jump disks are large (`StepGeometry`, mesh clause), so the hulls between two times have a modulus which is a function of `z`. Finite side: at finitely many times the survivor is a
fresh disk (`P488.StepOpen_of` with `OpenStep.Exterior`), whose boundary is near the trunk and the old boundary; the set taken off between two of these times lies between two near survivors.
The placement must be CHOSEN for this: a frame with `FanFull` alone may pull a small piece along the trunk. -/
def Gap2 : Prop := FineCoupled RingFine → FineCoupled (Both RingFine SweepFine)

/-- **The end of a caller in one disk.** The survivors shortly before the lifetime are small. Idea: from the late clause of `PathNearLate` (in `CallersNear`) the side sum stays small from some
time on, so there is no large jump any more; the survivor at step `l` is covered by the sets of the remaining steps (`SweepFine` on one short run) and the last survivor, which has a small
perimeter and touches the target; the limit survivors shrink to the target (`F04.ApproachesCorner`, `S07.CompletedSimpleTrunk`). Same `s` up to a minimum, all clauses are monotone in `s`. -/
def Gap3 : Prop := FineCoupled (Both RingFine SweepFine) → FineCoupled AllFine

/-- **Steps beside each other** (deterministic, one cut sphere). For partners `c` (cut sphere) and `c'` (capped disk) the states and events of the two traces have the same darts step by step.
Idea: `P659.descend_related` with `P659.SideData.across`, `P659.fresh_related` give `DiskRel`/`CallerRel` of the callers; the same relation holds for each state and each event of
the trace (the induction inside the proof of `descend_related`), also for the identification in `facePanel` (it is unique, all darts are read through injective dart maps). Then every flag of a cell or of a ring
slice has a partner at distance `< κ η` by `Beside`, as in `P660.cell_near` (proved) with `cell_touch`; points of empty disks and of tree edges through a flag at the same vertex. -/
def Gap4 : Prop := ∃ κ : ℝ, 0 < κ ∧ Transfer κ

/-- **The central ring** (deterministic, one cut sphere). `centralPanel` reads the ring of the marked loop; by `CutDarts` it is the ring word of the code, up to the choice of the identification, which is
unique because the marked flag is the start. The base number `n` is glued to a boundary slot of the blue disk, and at the same vertex the cap has the ring link of that slot (`P660Darts`, `P495.RingLabels`,
`ringSlot`). All triangles of the ring between two bases meet at one vertex of the blue disk, therefore at most two flags lie between. The statement leaves the orientation `σ` and the start `i₀` open. -/
def Gap5 : Prop := ∃ κ : ℝ, 0 < κ ∧ CentralTransfer κ

/-- **Balance of the ring slices** (finite, probability). For the central ring, and for every ring of the caller of one address, the outer and the inner
number of bases of EVERY slice differ by less than `ε P`, with probability tending to 1 (the clause `SliceBalance` of the contract, P1311). It follows from
the tightness `P1177.Gap1` (`P1311.SliceEstimate_of`). -/
def Gap6 : Prop := P1311.SliceEstimate

/-- **Children are found by requests** (one sample, deterministic for almost every limit). The child `i` of the limit node `a` is the jump number `bySize v i`; it has a positive time, and only finitely many jumps are larger
than a rational `ε` below its size, no jump has size exactly `ε`. By `PathNearLate` the finite path has near it exactly one step with nearly this jump, in the same chronological rank among the steps above `ε P` (`RingBalance` compares the two lengths of a ring);
the perimeters of the children converge to different numbers, so the order by perimeter is the order of the limit (for the second cutoff: `palmBlue / P → q.1`), and the survivor at the end has a small perimeter. Lemmas: `P661.limPath`, `P661J1` (J1 convergence of the path), `P660.bySize_onto`,
`P660.rankSet_ae`, `P487` (matching of jumps). -/
def Gap7 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ P x e H L, Seen Φ P x q e H L → ExplorationMesh (oneData P x H L) → PrimaryRequests (oneData P x H L)

/-- **Observations are Cauchy** (one sample, deterministic for almost every limit and almost all marks). Idea: jumps are dense in the life of every node, so each short run of steps contains a child with a fixed address, whose cell is near the limit cell; with `SweepMesh` a sweep is
within `ε` of the finitely many limit cells detached during it, in both directions (the finite cell also fills the limit cell: everything outside is near other limit cells). Tip and survivor: the same with `EndMesh`. A place on a ring or a
rim: the targets of the lists are dense, the survivor at the end of the run to a target is small and touches its slot, `RingMesh` fills the gaps. (`oneData` has one sample, so `∀ᵐ ω` is void there.) Marks are almost surely no jump times, no lifetimes and no ends; chronological selectors become primary addresses by `PrimaryRequests`.
Lemmas: `P661` (nodes, density of the marks), `P660.dense_cells`. -/
def Gap8 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ P x e H L, Seen Φ P x q e H L → ExplorationMesh (oneData P x H L) → PrimaryRequests (oneData P x H L) →
      PrimaryObservationCauchy (oneData P x H L)

/-- **T9 from the eight gaps, `S48.FanTheorem` and `S48.FanMesh`.** -/
theorem PairPlacement_plan (hF : CriticalFK.S48.FanTheorem) (hM : CriticalFK.S48.FanMesh) (g1 : CriticalFK.P660.Gap1) (g2 : CriticalFK.P660.Gap2)
    (g3 : CriticalFK.P660.Gap3) (g4 : CriticalFK.P660.Gap4) (g5 : CriticalFK.P660.Gap5) (g6 : CriticalFK.P660.Gap6) (g7 : CriticalFK.P660.Gap7)
    (g8 : CriticalFK.P660.Gap8) : CriticalFK.S48.PairPlacement := by
  intro Ω Z _ _ _ _ T Φ hΦ h0 P hP0 hP
  obtain ⟨m, hm, hX⟩ := g3 (g2 (g1 hF)) Ω Z T Φ hΦ h0
  obtain ⟨κ, k1, k2⟩ := g4
  obtain ⟨κ', k3, k4⟩ := g5
  obtain ⟨s, hs, Y, i1, i2, law, x, q, β, E, H, a1, a2, a3, a4, a5, a6⟩ := placed (X := FineAt AllFine Φ m) (B := P1311.SlicedUpTo) hΦ h0 hX
    P1311.sliced_mono (fun ε hε => P1311.sliced_likely g6 hε) hP0 hP
  refine ⟨s, hs, Y, i1, i2, law, x, q, β, fun y side => shutOf (E y side), H, a1, a2, a3, a4, a5,
    a6.mono fun y h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, ?_⟩
  have hPs : Tendsto (fun j => P (s j)) atTop atTop := hP.comp hs.tendsto_atTop
  -- what holds for almost every limit
  have hp := hΦ.2.2.2.1
  have hfb : IsProbabilityMeasure fairBit := P659.fairBit_probability
  have pair : ∀ {p : ℝ × (Bool → Z) → Prop}, (∀ᵐ q ∂pairFanLaw Φ, p q) → ∀ᵐ y ∂law, p (q y) := fun {p} h => by
    have h1 : ∀ᵐ v ∂law.map (fun y => (β y, q y)), p v.2 := by
      rw [a5]
      have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
      have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
      exact Measure.quasiMeasurePreserving_snd.ae h
    exact ae_of_ae_map (a4.prodMk a3).aemeasurable h1
  have side : ∀ {p : Z → Prop}, (∀ᵐ z ∂Φ.law, p z) → ∀ᵐ y ∂law, ∀ side, p ((q y).2 side) := fun {p} h => by
    refine pair (p := fun q => ∀ side, p (q.2 side)) (ae_all_iff.2 fun side => ?_)
    exact Measure.quasiMeasurePreserving_snd.ae ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) side).ae h)
  intro L hL
  have one : ∀ {p : Unit → Prop}, p () → ∀ᵐ u ∂(Measure.dirac () : Measure Unit), p u := fun h => Eventually.of_forall fun _ => h
  have one' : ∀ {p : Unit → Prop}, (∀ᵐ u ∂(Measure.dirac () : Measure Unit), p u) → p () := fun h => by rwa [ae_dirac_eq, eventually_pure] at h
  have key : ∀ᵐ y ∂law, Seen Φ (P ∘ s) (fun j => x j y) (q y) (fun side => shutOf (E y side)) (H y) (L y) ∧
      ExplorationMesh (oneData (P ∘ s) (fun j => x j y) (H y) (L y)) ∧ PrimaryCellsFill (oneData (P ∘ s) (fun j => x j y) (H y) (L y)) := by
    filter_upwards [a6, hL, side hm, side (P661.side_good P661.fanNodes hΦ), side (onto_ae hΦ), side (hM Ω Z T Φ hΦ)]
      with y ⟨b1, b2, b3, b4, b5⟩ ⟨b6, b7⟩ b8 b9 b10 b11
    let R : P661.Raw Z Unit := ⟨Measure.dirac (), P ∘ s, fun j _ => x j y, fun _ => (β y, q y), fun _ side => shutOf (E y side), fun _ j => H y j⟩
    have hc : R.Conv Φ () := P661.conv_of h0 hPs ⟨b3, fun ε hε => (b4 ε hε).1, fun ε hε => (b4 ε hε).2⟩ b1 fun s => (b9 s).1
    have ht : ∀ A, (L y).tree A = .inr (P661.treeLim Φ (β y, q y) A) := fun A => tendsto_nhds_unique (b6 A) (hc A)
    have ho : ∀ side a, P661.sideOf (sideAddress side a) = (side, a) := fun side a => by cases side <;> cases a <;> rfl
    have hsz : ∀ side a, 0 < Φ.size ((q y).2 side) a := fun side => (b5.1 side).2.1
    have hsl : SliceBalance (oneData (P ∘ s) (fun j => x j y) (H y) (L y)) () :=
      P1311.slice_balance_of (p := oneData (P ∘ s) (fun j => x j y) (H y) (L y)) (ω := ()) hPs b5.2.1
    refine ⟨⟨fun j => hP0 _, hPs, b1, b2, b4, b6, b7⟩, one ⟨?_, ?_, fun ε hε => ⟨?_, fun A => ?_⟩, hsl.ring, hsl⟩, one ?_⟩
    · exact sweep_mesh k1 k2 hPs b1 b8 b5 b4
    · refine end_mesh k1 k2 hPs b1 b8 b5 b4 (fun side a => ?_) fun side a v hv => ?_
      · have h := (b9 side).1.regular a
        exact ENNReal.toReal_pos h.1.ne' h.2.1.ne
      · rw [ht] at hv
        obtain rfl := Sum.inr.inj hv
        unfold P661.treeLim
        rw [ho]; rfl
    · exact ring_central k2 k3 k4 h0 hPs b1 b5 hε
    · exact ring_faces k1 k2 hPs b1 b8 b5 b4 hε A
    · intro U hU ⟨u, hu⟩
      obtain ⟨side, h1⟩ : ∃ side, u ∈ range (shutOf (E y side)) := by
        have h1 : u ∈ range (shutOf (E y false)) ∪ range (shutOf (E y true)) := by rw [b2.2.2.1]; trivial
        exact h1.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨a, h2⟩ := cell_inside (b9 side).2 (b10 side) (b11 side) (E y side) hU ⟨u, hu, h1⟩
      have hn : (L y).node (sideAddress side a) = some (P661.treeLim Φ (β y, q y) (sideAddress side a)) := by
        unfold PrimaryLimit.node; rw [ht]
      have hA : 0 < ((q y).1 * Φ.size ((q y).2 side) a) ^ 2 * (T.disk (Φ.node ((q y).2 side) a)).totalArea :=
        mul_pos (pow_pos (mul_pos b1 (hsz side a)) 2) ((b9 side).2 a).1.1.2.2.2.1
      have hA' : (L y).area (sideAddress side a) =
          ENNReal.ofReal (((q y).1 * Φ.size ((q y).2 side) a) ^ 2 * (T.disk (Φ.node ((q y).2 side) a)).totalArea) := by
        unfold PrimaryLimit.area; rw [hn]; unfold P661.treeLim; rw [ho]; rfl
      refine ⟨sideAddress side a, ⟨_, ht _⟩, ?_, ?_, ?_, ?_⟩
      · change closure ((L y).cell (sideAddress side a)) ⊆ U; rw [b7]; exact h2
      · have h3 : (L y).perimeter (sideAddress side a) = (q y).1 * Φ.size ((q y).2 side) a := by
          unfold PrimaryLimit.perimeter; rw [hn]; unfold P661.treeLim; rw [ho]
          change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
          rw [P661.limPath_start, (b9 side).1.one, mul_one]
        change 0 < (L y).perimeter (sideAddress side a); rw [h3]; exact mul_pos b1 (hsz side a)
      · change 0 < (L y).area (sideAddress side a); rw [hA']; exact ENNReal.ofReal_pos.2 hA
      · change (L y).area (sideAddress side a) < ⊤; rw [hA']; exact ENNReal.ofReal_lt_top
  have req : ∀ᵐ y ∂law, PrimaryRequests (oneData (P ∘ s) (fun j => x j y) (H y) (L y)) := by
    filter_upwards [key, pair (g7 Ω Z T Φ hΦ h0)] with y h1 h2 using h2 _ _ _ _ _ h1.1 h1.2.1
  intro p
  refine ⟨key.mono fun y h => one' h.2.1, key.mono fun y h => one' h.2.2, req.mono fun y h => one' h, fun h => ?_⟩
  filter_upwards [key, req, pair (g8 Ω Z T Φ hΦ h0)] with y h1 h2 h3 using one' (h3 _ _ _ _ _ h1.1 h1.2.1 h2 h)

end CriticalFK.P660
#print axioms CriticalFK.P660.PairPlacement_plan
