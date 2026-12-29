import CriticalFK.P658Probability
import CriticalFK.P658NodeWitness

/-! Nine independent obligations for T6 and T7. Their intermediate contracts
are definitions in P658Data and P658Contracts, not additional assumptions of
the final statements. The assembly below does not claim the gaps are proved. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P658
open S48

/-- Couple the root word and its original numbers, conditional on its window.
Use P483.mixed (P483Mix), P488Tools, CallerExplores and FanBranch's word law.
Keep the window on BOTH sides; localize its width away from zero. TailSmall
controls the tail from the SAME cutoff/time change; FiniteLifetime controls
the number of remaining steps. Compare root entries by rotation and the
start window, then disintegrate to the given fan sample. -/
def Gap1 : Prop :=
  FanBranch → CallerExplores → RootsFree → UniformStart → FiniteFresh →
    TailSmall → S03.U3_ringConcentration → FiniteLifetime → RootCoupling

/-- Couple two limit fans with nearby starts by their common disk and marks.
Use IsFan's conditional independence given ALL numbers and its IsRedraw
kernel; expose a finite ancestor-closed address set. First eligible indices
are locally constant off endpoint events. Treat empty inherited rims as
births and use FanJumpSizes to preserve the size order. Couple arbitrary
realizations by disintegration. -/
def Gap2 : Prop :=
  RootsFree → FanJumpSizes → WindowStability

/-- Construct RawCoupling using the two supplied kernel contracts and the IH.
Use P488Kernel.exists_kernel and P488Recon.exists_recon as templates.
WindowStability gives finitely many local charts for widths at least w₀;
choose one kernel per (perimeter,i,j). Replay FanBranch's SameRun through
its slot maps, preserving original target lists and unused source numbers.
Rims/pinches and endpoint avoidance give EntryNear; distinct limiting entry
positions give eventual distinct slots. Distinct jumps give Ranked. -/
def Gap3 : Prop :=
  FanBranch → FanExists → FanJumpSizes → CallerExplores → RootsFree →
    TailSmall → S03.U3_ringConcentration → RootCoupling → WindowStability → RawCoupling

/-- Refine an arbitrary Raw coupling, without replacing its joint law.
Use StepConsistency and StepArea after localizing each conditional window
and random child perimeter. Start with the leaf masses; work upwards and
then diagonalize over the countably many addresses. RootsFree handles
fresh rerootings; IsFan and FanJumpSizes give Regular on the sample space.
Use P487.level_consistent and its bad-event bounds for conditional laws;
compare P492Induction and P492SampleStep. -/
def Gap4 : Prop :=
  FanBranch → RootsFree → FanJumpSizes → StepConsistency → StepArea → RefineCoupling

/-- Glue a Refined deterministic sample by induction on the remaining depth.
Use P492.sample_step as a template and the four level statements below.
LeafConvergence supplies boundary frames. NodeData.trace and Ranked carry
child frames through actual darts; transport the source-rooted parent frame
back to the original chosen cap. Control full cells, including their edge
skeletons, and use NumberConvergence in that frame. -/
def Gap5 : Prop :=
  LevelMap → LevelLifts → NearHomeomorphism → LevelNear → GlueFrames

/-- Code a finite fan readout by its finite traces and finitely many seed
coordinates, adapting P492NearEvent; fixed-section FanMeasurable alone
must not be mistaken for joint measurability. Separate the continuously
varying numeric comparisons from the countable combinatorial readout.
P658Probability already proves the subsequent sequence and probability
reductions. -/
def Gap6 : Prop :=
  FanMeasurable → JointEvents

/-- Resolve one fine-generation frame, retaining that same frame for areas.
Adapt P492SplitArea, P492CellMass and P492ResolvedArea to node/viewFrom;
T.shift is NOT the fan subtree. Use finite generation masses, exact full
flag accounting, and WeakAreaTransfer; bound the remaining half ring by
the lower perimeter threshold. FanMesh supplies small deep cells; the
all-depth coupling premise also supplies the correct ranks. -/
def Gap7 : Prop :=
  FanMesh → S09.WeakAreaTransfer → Resolution

/-- Extract fixed depth, tolerance and perimeter thresholds from Resolution.
Use countable finite readout codes to get measurable majorants
for the uniform-in-input resolution events. Increasing their finite unions
gives a high-probability event; shrink the tolerance using P658Near.
The final union bound and the use of fan_all are already proved below.
All three conclusions use the original fine frame. -/
def Gap8 : Prop :=
  FanMeasurable → Resolution → UniformResolution

/-- Bound the expected finite lifetime by C times the peeling clock.
P483Square.exists_clock only gives order p^2/log p, which is insufficient.
Sharpen the one-step drift (P483Drift/P483Step) to obtain a Lyapunov function
of order p/log p; use P483Words.steps_le and the prefix cylinder law to sum
survival probabilities. This is the finite analogue of S07.L5_1's last
clause; that limit-law inequality does not imply a finite mean bound.
Handle the bounded perimeters separately. -/
def Gap9 : Prop :=
  FiniteLifetime

theorem FanStep_plan
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6)
    (h9 : Gap9)
    (hBranch : CriticalFK.S48.FanBranch)
    (hExists : CriticalFK.S48.FanExists)
    (hJumps : CriticalFK.S48.FanJumpSizes)
    (hCaller : CriticalFK.S48.CallerExplores)
    (hRoots : CriticalFK.S48.RootsFree)
    (hUniform : CriticalFK.S48.UniformStart)
    (hFresh : CriticalFK.S48.FiniteFresh)
    (hTail : CriticalFK.S48.TailSmall)
    (hRing : CriticalFK.S03.U3_ringConcentration)
    (hCons : CriticalFK.S48.StepConsistency)
    (hArea : CriticalFK.S48.StepArea)
    (hMap : CriticalFK.S48.LevelMap)
    (hLifts : CriticalFK.S48.LevelLifts)
    (hHome : CriticalFK.S48.NearHomeomorphism)
    (hNear : CriticalFK.S48.LevelNear)
    (hMeas : CriticalFK.S48.FanMeasurable) : CriticalFK.S48.FanStep := by
  have root : RootCoupling := h1 hBranch hCaller hRoots hUniform hFresh hTail hRing h9
  have stable : WindowStability := h2 hRoots hJumps
  have raw : RawCoupling := h3 hBranch hExists hJumps hCaller hRoots hTail hRing root stable
  have refined : RefineCoupling := h4 hBranch hRoots hJumps hCons hArea
  have glue : GlueFrames := h5 hMap hLifts hHome hNear
  intro Ω _ _ T d hd Z _ _ Φ hΦ
  apply fanCoupled_of_subsequences
  intro ε hε k w hkw
  obtain ⟨r, hr, Q, hQ, hgood⟩ := fan_sequence raw refined glue hΦ d hd k w hkw
  refine ⟨r, hr, ?_⟩
  exact coupledUpTo_of_sequence (h6 hMeas Ω Z T Φ hΦ) hQ (w ∘ r) (d + 1) hε
    (hgood.mono fun z hz => hz ε hε)

theorem FanTheorem_plan
    (h7 : Gap7) (h8 : Gap8)
    (hStart : CriticalFK.S48.FanStart)
    (hStep : CriticalFK.S48.FanStep)
    (hMesh : CriticalFK.S48.FanMesh)
    (hMeas : CriticalFK.S48.FanMeasurable)
    (hWeak : CriticalFK.S09.WeakAreaTransfer) : CriticalFK.S48.FanTheorem := by
  intro Ω Z _ _ _ _ T Φ hΦ hstart d ε hε
  have hall : ∀ D, AllCoupled T D := fun D => fan_all hStart hStep D
  obtain ⟨D, _, δ, hδ, hδε, N, G, hG, hsmall, hresolve⟩ :=
    h8 hMeas (h7 hMesh hWeak) Ω Z T Φ hΦ hstart hall d ε (ε / 2) hε (by positivity)
  obtain ⟨ζ, _, hcouple⟩ := hall D Z Φ hΦ δ hδ
  filter_upwards [hcouple, eventually_ge_atTop N] with k hk hN
  exact coupled_full_of_good hN hδ.le (by positivity) (by linarith) hG hsmall hresolve
    (fanLaw_perimeter k) (hk none hstart)

#print axioms FanStep_plan
#print axioms FanTheorem_plan
end CriticalFK.P658
