import CriticalFK.I01StatementsActualSpatial
import CriticalFK.F08Definitions
import CriticalFK.P559PlanDefs

/-! P593. The kernels N of `I01.E7_2_embedded_actual`. They read the reference laws and Borel maps h n, which find the
normalised continuations of a block with n terminals from its payload and its normalised entry modes, for ALL extractions
at once (`Finds`). Named statements give such a map for each extraction separately, and N may not depend on the extraction. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P593
open I01

abbrev ModeArray := ℕ → EntryMode
/-- Payload with entry modes. -/
abbrev Sight := BlockPayload × ModeArray
abbrev Shape := Unit ⊕ P559.NodeShape

def normalModes (I : ModeArray) : ModeArray := fun i => normalMode (I i)
def normalTrees (I : ModeArray) (G : TreeArray) : TreeArray := fun i => normalTree (I i) (G i)

/-- Number of terminals of a block; blocks of one local type have the same number. -/
def terminals (c : FiniteChartCode) (b : Fin c.blocks) : ℕ := (compiledLayout c b).terminals.length

section
variable {Ω : Type}
/-- Payload and normalised modes of block b. -/
def sight (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) : Sight :=
  ((L.actual c b z).2,normalModes ((L.cut c z).2.1 (some b)))
/-- Normalised continuations of block b. -/
def trees (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) : TreeArray :=
  normalTrees ((L.cut c z).2.1 (some b)) ((L.cut c z).2.2 (some b))
end

/-- Every block of every chart of every extraction has the property, almost surely. -/
def Always (S : ∀ {Ω : Type}, BlockLimits Ω → (c : FiniteChartCode) → Fin c.blocks → Ω × MosaicMarks → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c : FiniteChartCode, c.Separable → ∀ b : Fin c.blocks, ∀ᵐ z ∂allChartMeasure p c, S L c b z

/-- The reading Ψ of the continuations is one Borel function of the sight, for all extractions. -/
def Reads {Z : Type} [MeasurableSpace Z] (Ψ : TreeArray → Z) : Prop :=
  ∃ H : ℕ → Sight → Z, (∀ n, Measurable (H n)) ∧
    Always fun L c b z => H (terminals c b) (sight L c b z) = Ψ (trees L c b z)

def shapes (G : TreeArray) : ℕ → S12.Address → Shape := fun i a => P559.nodeShape (G i a)
def areas (G : TreeArray) : ℕ → S12.Address → ℝ≥0∞ := fun i a => P559.nodeArea (G i a)
def rootShapes (G : TreeArray) : ℕ → Shape := fun i => P559.nodeShape (G i [])
def lowerShapes (G : TreeArray) : ℕ → S12.Address → Shape := fun i a => if a = [] then .inl () else P559.nodeShape (G i a)

/-- The areas are one Borel function of sight and shapes, for all extractions. -/
def AreasRead : Prop :=
  ∃ H : Sight × (ℕ → S12.Address → Shape) → ℕ → S12.Address → ℝ≥0∞, Measurable H ∧
    Always fun L c b z => H (sight L c b z,shapes (trees L c b z)) = areas (trees L c b z)

/-- The maps h n find the normalised continuations, for all extractions. -/
def Finds (h : ℕ → Sight → TreeArray) : Prop :=
  Always fun L c b z => h (terminals c b) (sight L c b z) = trees L c b z

/-! The kernel of one block. -/

def toCondition (e : EntryData) : (BlockParameter × ModeArray) × TreeArray := ((e.1,e.2.1),e.2.2)
theorem toCondition_measurable : Measurable toCondition :=
  (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd

/-- Law of the payload under r, given parameter, modes i and the continuations h(payload, i). -/
def blockKernel (h : Sight → TreeArray) (r : Measure (BlockParameter × BlockPayload)) : Kernel EntryData BlockPayload :=
  if H : Measurable h ∧ IsFiniteMeasure r then
    letI := H.2
    (F08.blockPosterior (fun _ : Unit => r) (fun _ => h) (fun _ => H.1) ()).comap toCondition toCondition_measurable
  else Kernel.const _ (Measure.dirac (Classical.choice inferInstance))

instance blockKernel_markov (h r) : IsMarkovKernel (blockKernel h r) := by
  unfold blockKernel
  split_ifs with H
  · have := H.2; infer_instance
  · infer_instance

/-- The kernels N. -/
def kernels (h : ℕ → Sight → TreeArray) (ρ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload))
    (c : FiniteChartCode) (b : Fin c.blocks) : Kernel EntryData BlockPayload := blockKernel (h (terminals c b)) (ρ c b)

instance kernels_markov (h ρ c b) : IsMarkovKernel (kernels h ρ c b) := blockKernel_markov _ _

theorem kernels_same (h ρ) {c c' : FiniteChartCode} {b : Fin c.blocks} {b' : Fin c'.blocks}
    (hs : SameLocal ⟨c,b⟩ ⟨c',b'⟩) (hr : ρ c b = ρ c' b') : kernels h ρ c b = kernels h ρ c' b' := by
  have : terminals c b = terminals c' b' := hs.2.2.2.2.2.1
  unfold kernels
  rw [hr, this]

end CriticalFK.P593
