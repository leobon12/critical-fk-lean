import CriticalFK.P1302Repair
import CriticalFK.P1300Repair
import CriticalFK.P1118
import CriticalFK.P1297Endpoints

/-! P1302: the objects of the likelihood bound: bounds of one chart, the reference envelope of a
raw key with its powers of `peelingTime P` and `P`, and the raw keys with resampled private tapes. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01

/-- The two missing clauses: `MarksSeparate`, and P1300's repair (b): a designated bridge owns
its glued edges, so it does not lie inside of a retained disk. -/
def Proper (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  MarksSeparate (mosaicRequests c.key.requests) m ∧
  (finiteMosaicPieces x P c.key.requests m).Pairwise
    (fun p q => Disjoint (P1300.ownedDarts p) (P1300.ownedDarts q))

/-- Macroscopic sizes of a piece: perimeters before and after it; for a designated jump
also the perimeter of the child and the length of the ring word. -/
def pieceSizes {x : PalmSample} (p : MosaicPiece x) : List ℕ :=
  (p.before.toList ++ p.after.toList).map (·.disk.filling.1) ++
    if p.request.isJump then p.events.flatMap fun e => e.child.filling.1 ::
      (match e.step with | .face _ runs => [runs.length] | _ => []) else []

/-- Lengths of the rims on which the sources and targets of the chart are drawn. -/
def rimSizes (c : FiniteChartCode) (x : PalmSample) : List ℕ :=
  c.key.marks.map fun a => ((mosaicCaller x a.1).map (·.originalRim.length)).getD 0

/-- Number of bases of the central ring up to the second outer one. The flag which starts the word may
lie inside of a red run, so the first run is read with a weight (its length); it must be bounded. -/
def centralHead (x : PalmSample) : ℕ :=
  ((List.finRange (centralPanel x).length).filter fun i => (centralPanel x).baseIndex i = 0).length

/-- Every sweep cuts off a disk of positive perimeter. This excludes exponentially rare charts in which
a sweep along a bare tree lies inside of a retained disk without owning any edge there. -/
def LiveSweeps {x : PalmSample} (l : List (MosaicPiece x)) : Prop :=
  ∀ p ∈ l, p.request.isSweep = true → ∃ e ∈ p.events, 0 < e.child.filling.1

/-- The chart lies in the compact tube number K. -/
def InBounds (c : FiniteChartCode) (K P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  (∀ n ∈ (finiteMosaicPieces x P c.key.requests m).flatMap pieceSizes ++ rimSizes c x ++
    [palmBlue x, palmRed x], P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * P) ∧
  (∀ i, |((chartCoordinates c.key x P m).Y i : ℝ)| ≤ K * P) ∧
  (∀ i, F05.peelingTime P / K ≤ (chartCoordinates c.key x P m).elapsed i ∧
    ((chartCoordinates c.key x P m).elapsed i : ℝ) ≤ K * F05.peelingTime P) ∧
  (∀ j, P / K ≤ (mosaicOuter x P c.key.requests m j : ℝ)) ∧
  (∀ j, |((chartCoordinates c.key x P m).e j : ℝ)| ≤ K * Real.sqrt P) ∧
    (centralHead x : ℝ) ≤ K ∧ LiveSweeps (finiteMosaicPieces x P c.key.requests m)

/-- Sweeps which end at a neutral mark. -/
def clockMarks (c : FiniteChartCode) : ℕ :=
  ((mosaicRequests c.key.requests).filter fun q => match q with
    | .sweep _ _ (.mark _ _ _) => true | _ => false).length

/-- Ring slices which end at a neutral mark. -/
def ringMarks (c : FiniteChartCode) : ℕ :=
  ((mosaicRequests c.key.requests).filter fun q => match q with
    | .chunk _ _ _ (.mark _ _ _) | .central _ (.mark _ _ _) => true | _ => false).length

abbrev blockSweeps (c : FiniteChartCode) (b : Fin c.blocks) : ℕ := (compiledLayout c b).sweeps.length

/-- Rank of the image lattice of one block. -/
def blockRank (c : FiniteChartCode) (b : Fin c.blocks) : ℕ :=
  Module.finrank ℤ ((compiledProgram c).compile.lattice b)

def freeSweeps (c : FiniteChartCode) : ℕ :=
  (Finset.univ.filter fun i : Fin c.key.schema.sweeps => ¬ c.sweepRetained i.val).card

def freeChunks (c : FiniteChartCode) : ℕ :=
  (Finset.univ.filter fun j : Fin c.key.schema.chunks => ¬ c.chunkRetained j).card

/-- Powers in the mass of one raw key: a duration costs `1/T`, a first coordinate which is not an
endpoint of a sweep costs `1/P`, a nuisance discrepancy costs `1/√P`. -/
def envScale (c : FiniteChartCode) (P : ℝ) : ℝ :=
  F05.peelingTime P ^ (-(c.key.schema.sweeps : ℤ)) *
    P ^ (2 * (c.key.schema.sweeps : ℤ) - c.firsts) * Real.sqrt P ^ (-(freeChunks c : ℤ))

/-- Powers in the reference mass of one block atom. -/
def blockScale (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) : ℝ :=
  F05.peelingTime P ^ (-(blockSweeps c b : ℤ)) * P ^ (2 * (blockSweeps c b : ℤ) - blockRank c b)

/-- Size of the normalizer of the nuisance stage. -/
def nuisanceScale (c : FiniteChartCode) (P : ℝ) : ℝ :=
  F05.peelingTime P ^ (freeSweeps c : ℤ) * Real.sqrt P ^ (freeChunks c : ℤ) *
    P ^ ((c.firsts : ℤ) - (∑ b, (blockRank c b : ℤ)) - 2 * freeSweeps c)

/-- Weights of words, decorations, runs and terminal disks of one block. -/
def blockWords {c : FiniteChartCode} {b : Fin c.blocks} (a : BlockAtom c b) : ℝ≥0∞ :=
  (∏ i, ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.1.1.1.2 i k).1) *
    stepDecorationMass (a.1.1.1.2 i k).1 (a.1.1.1.2 i k).2) *
  (∏ j, S13.chunkMass (a.1.1.2.1 j) (a.1.1.2.2 j)) *
  ∏ j, S13.terminalAtomMass (some (a.2 j).1) (a.2 j)

/-- Weights of the nuisance words. -/
def nuisanceWords {c : FiniteChartCode} (n : NuisanceStage c) : ℝ≥0∞ :=
  ∏ i, if c.sweepRetained i.val then 1 else P1297.rawWordWeight (n.2.2 i)

/-- The envelope: up to constants the mass of the key k in the chart law and in the reference. -/
def envelope (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ℝ≥0∞ :=
  ENNReal.ofReal (envScale c P) * ((∏ b, blockWords (k.1 b)) * nuisanceWords k.2)

/-- The normalizer of the nuisance stage. -/
def nuisanceTotal (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) : ℝ≥0∞ :=
  S13.atomicLaw (nuisanceMass c P a) univ

/-- The same marked map with another tape. -/
def setTape (x : PalmSample) (u : Seeds) : PalmSample := ⟨x.1,((x.2.1.1,u),x.2.2)⟩

/-- Absolute end of the cut which a piece makes, and the length of the cut ring. A clock is cut
after `last` steps, a ring of length n after `outerStop` outer edges. -/
def place {x : PalmSample} (p : MosaicPiece x) : ℕ × ℕ :=
  match p.request with
  | .sweep _ _ _ => (p.last, 0)
  | .central _ _ => (p.outerStop, palmBlue x)
  | .chunk _ _ _ _ => (p.outerStop, match ((p.events.head?).map (·.step) : Option F14.Step) with
      | some (.face _ runs) => runs.length | _ => 0)
  | _ => (0,0)

def places (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : List (ℕ × ℕ) :=
  (finiteMosaicPieces x P c.key.requests m).map place

/-- A chart in the tube, with places s, key k and with the retained disks l. -/
def Hits (c : FiniteChartCode) (K P : ℝ) (m : MosaicMarks) (k : RawChartKey c)
    (l : P1118.DiskLists c) (s : List (ℕ × ℕ)) (x : PalmSample) : Prop :=
  c.Realized x P m ∧ Proper c x P m ∧ InBounds c K P x m ∧ rawChartKey c x P m = k ∧
    P1118.listsOf c x P m = l ∧ places c x P m = s

/-- Maps which have such a chart for SOME seeds inside of the retained disks. The seeds which
the exploration reads are those of x; the private seeds are forgotten. -/
def Shadow (c : FiniteChartCode) (K P : ℝ) (m : MosaicMarks) (k : RawChartKey c)
    (l : P1118.DiskLists c) (s : List (ℕ × ℕ)) : Set PalmSample :=
  {x | ∃ u : Seeds, Hits c K P m k l s (setTape x u) ∧
    ∀ q ∉ range (P1118.listIndex c l), u q = P562.palmTape x q}

end CriticalFK.P1302
