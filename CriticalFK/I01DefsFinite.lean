import CriticalFK.ST4Finite
import CriticalFK.ST1RandomModel
import CriticalFK.ST4Convergence
import CriticalFK.S03DefsTutte
import CriticalFK.S03DefsGluing
import CriticalFK.S08DefsPeeling
import CriticalFK.S11DefsPools
import CriticalFK.S19DefsEndpoint

/-! The finite probability space. All decorations are sampled once, before
any query. Query histories are keys, not independent copies of the map. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.I01

/-- Six disjoint supplies: loop signs, birth sources, private targets,
auxiliary phase, sampling, and reference augmentation. -/
abbrev SeedKey := Fin 6 × List ℕ × ℕ
abbrev Seeds := SeedKey → ℝ

def seedLaw : Measure ℝ := volume.restrict (Ico 0 1)
def seedsLaw : Measure Seeds := Measure.infinitePi (fun _ => seedLaw)

/-- Natural index k denotes exactly k+1 primal edges, as in ST4. -/
abbrev FiniteSample (k : ℕ) := ST1.Sample (ST4.size k) × Seeds

def finiteLaw (k : ℕ) : Measure (FiniteSample k) :=
  (ST1.sampleMeasure (ST4.size k)).prod seedsLaw

def finiteMap {k : ℕ} (x : FiniteSample k) : ST1.F (ST4.size k) := x.1.1

def loopSign (u : Seeds) (physicalLoop : ℕ) : Bool :=
  decide (u (0, [], physicalLoop) < 1 / 2)

def sourceSeed (u : Seeds) (birth : List ℕ) : ℝ := u (1, birth, 0)
def targetSeed (u : Seeds) (caller : List ℕ) (j : ℕ) : ℝ := u (2, caller, j)
def phaseSeed (u : Seeds) : ℝ := u (3, [], 0)
def samplingSeed (u : Seeds) (query : List ℕ) (j : ℕ) : ℝ := u (4, query, j)
def augmentationSeed (u : Seeds) (birth : List ℕ) (j : ℕ) : ℝ := u (5, birth, j)

/-- An invalid key value is clamped. Under seedLaw it lies in [0,1).
The result is an occurrence, never a quotient vertex. Zero perimeter is none. -/
def cyclicSlot (p : ℕ) (u : ℝ) : Option (Fin p) :=
  if hp : 0 < p then some ⟨⌊u * p⌋₊ % p, Nat.mod_lt _ hp⟩ else none

/-- Total relational selection: failure stays visible. Only the exact
permutation relation of S03 is used; no convergence/estimate enters selection. -/
def tutte {k : ℕ} (x : FiniteSample k) : Option S03.ColoredSphere :=
  if h : ∃ T, S03.TutteRelation (ST1.representative x.1.1) T
  then some h.choose else none

def finiteArea {k : ℕ} (x : FiniteSample k) := ST4.embeddedArea (ST1.representative x.1.1).1 x.1.2

def finiteLoops {k : ℕ} (x : FiniteSample k) := ST4.loopCollection (ST1.representative x.1.1).1 (ST1.representative x.1.1).2 x.1.2

def finiteMesh {k : ℕ} (x : FiniteSample k) := (ST4.flagMesh (ST1.representative x.1.1).1 x.1.2 : ℝ)

/-- The original all-edge graph, through dart occurrences. -/
def vertexLocation {k : ℕ} (x : FiniteSample k) (v : S19.FiniteDart k) :=
  S19.location x.1 v
def edgeDistance {k : ℕ} (x : FiniteSample k) (u v : S19.FiniteDart k) :=
  S19.primalDistance x.1 u v

def triangleUnit (k : ℕ) : ℝ≥0∞ := (2 * (k + 1 : ℕ) : ℝ≥0∞)⁻¹
def flagUnit (k : ℕ) : ℝ≥0∞ := (4 * (k + 1 : ℕ) : ℝ≥0∞)⁻¹
def perimeterUnit (k : ℕ) : ℝ := S03.B (k + 1)

/-- The exact ring cut is the owner's selected cut. -/
def ringCut {n : ℕ+} (L : S03.MarkedLoop n) := S03.selectedCut L

theorem tutte_spec {k : ℕ} (x : FiniteSample k)
    (h : ∃ T, S03.TutteRelation (ST1.representative x.1.1) T) :
    ∃ T, tutte x = some T ∧ S03.TutteRelation (ST1.representative x.1.1) T := by
  exact ⟨h.choose, by simp [tutte, h], h.choose_spec⟩

@[simp] theorem source_reused (u : Seeds) (birth : List ℕ) :
    sourceSeed u birth = sourceSeed u birth := rfl

end CriticalFK.I01
