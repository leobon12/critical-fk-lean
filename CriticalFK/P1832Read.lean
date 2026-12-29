import CriticalFK.P1831Settled
import CriticalFK.P594Topology
import CriticalFK.P186Joint
import CriticalFK.P149MeasureSpace

/-! P1832. Finite readouts of one sample (tree, distances of all cells to rational points, history), their limits, and the
transfer: a variable which is a Borel function of the limit history is settled (`settled_of_read`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1832
open I01 P704

/-- Distance of a set to a rational point; -1 for the empty set. -/
def setDist (S : Set ST1.Sphere) (v : RationalBall) : ℝ := if S.Nonempty then Metric.infDist (rationalCenter v) S else -1

/-- The cell of a finite caller in the uniformized sphere. -/
def finiteCell (z : PalmSample) (a : S12.Address) : Set ST1.Sphere :=
  match finiteCaller z a with
  | none => ∅
  | some c => ST4.uniformization (ST1.representative z.2.1.1.1).1 z.2.1.1.2 '' c.disk.cell

/-- What has to be read: the tree, and the places of all cells. -/
abbrev Shown := S12.PrimaryInput × (S12.Address → RationalBall → ℝ)

/-- Shown data and history of one finite sample with extra seeds. -/
def finiteRead (P : ℝ) (q : PalmSample × Pool) : Shown × P1831.History :=
  ((finitePrimary q.1 P (pairAreaUnit P),fun a v => setDist (finiteCell q.1 a) v),P1831.history P q.1 q.2)

/-- Convergence in probability, said with subsequences: every subsequence has a further one along which f converges almost surely. -/
def SubLimit {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E] (μ : Measure Ω) (f : ℕ → Ω → E) (F : Ω → E) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂μ, Tendsto (fun j => f (r (s j)) ω) atTop (𝓝 (F ω))

/-- R is the limit of the finite readouts of the samples z j with units P j. -/
def ReadsTo {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (P : ℕ → ℝ) (z : ℕ → Ω → PalmSample)
    (R : Ω × Pool → Shown × P1831.History) : Prop :=
  AEMeasurable R (μ.prod poolLaw) ∧ SubLimit (μ.prod poolLaw) (fun j p => finiteRead (P j) (z j p.1,p.2)) R

/-- Tree and places are one Borel function of the history. -/
def Decided {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (R : Ω × Pool → Shown × P1831.History) : Prop :=
  ∃ φ : P1831.History → Shown, Measurable φ ∧ ∀ᵐ p ∂μ.prod poolLaw, (R p).1 = φ (R p).2

theorem SubLimit.prod {Ω E F : Type} [MeasurableSpace Ω] [TopologicalSpace E] [TopologicalSpace F] {μ : Measure Ω}
    {f : ℕ → Ω → E} {F₁ : Ω → E} {g : ℕ → Ω → F} {G : Ω → F} (h : SubLimit μ f F₁) (h' : SubLimit μ g G) :
    SubLimit μ (fun j ω => (f j ω,g j ω)) fun ω => (F₁ ω,G ω) := by
  intro r hr
  obtain ⟨s, hs, a⟩ := h r hr
  obtain ⟨t, ht, b⟩ := h' (r ∘ s) (hr.comp hs)
  refine ⟨s ∘ t, hs.comp ht, ?_⟩
  filter_upwards [a, b] with ω a b
  exact (a.comp ht.tendsto_atTop).prodMk_nhds b

theorem SubLimit.of_ae {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E] {μ : Measure Ω} {f : ℕ → Ω → E} {F : Ω → E}
    (h : ∀ᵐ ω ∂μ, Tendsto (fun j => f j ω) atTop (𝓝 (F ω))) : SubLimit μ f F := fun _ hr =>
  ⟨id, strictMono_id, h.mono fun _ h => h.comp hr.tendsto_atTop⟩

theorem SubLimit.sub {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E] {μ : Measure Ω} {f : ℕ → Ω → E} {F : Ω → E}
    (h : SubLimit μ f F) {t : ℕ → ℕ} (ht : StrictMono t) : SubLimit μ (fun j => f (t j)) F := fun r hr =>
  h (t ∘ r) (ht.comp hr)

/-- From the first factor to the product. -/
theorem SubLimit.lift {Ω E O : Type} [MeasurableSpace Ω] [MeasurableSpace O] [TopologicalSpace E] {μ : Measure Ω} {ν : Measure O}
    [SFinite ν] {f : ℕ → Ω → E} {F : Ω → E} (h : SubLimit μ f F) : SubLimit (μ.prod ν) (fun j p => f j p.1) fun p => F p.1 := by
  intro r hr
  obtain ⟨s, hs, a⟩ := h r hr
  have q : Measure.QuasiMeasurePreserving Prod.fst (μ.prod ν) μ := Measure.quasiMeasurePreserving_fst
  exact ⟨s, hs, q.ae a⟩

/-! The topology of the history. -/

instance finite_second : SecondCountableTopology (FiniteMeasure ST1.Sphere) := P186.secondCountable_finiteMeasure
instance finite_metrizable : TopologicalSpace.PseudoMetrizableSpace (FiniteMeasure ST1.Sphere) :=
  P186.isInducing_readout.pseudoMetrizableSpace
instance finite_borel : BorelSpace (FiniteMeasure ST1.Sphere) := QLE.Ap.borelSpace_finiteMeasure
instance collection_second : SecondCountableTopology ST3.LoopCollection := ST3.collection_polish.toSecondCountableTopology

instance history_metrizable : TopologicalSpace.PseudoMetrizableSpace P1831.History := inferInstance
instance history_second : SecondCountableTopology P1831.History := inferInstance
instance history_borel : BorelSpace P1831.History := inferInstance
instance shown_borel : BorelSpace Shown := inferInstance
instance shown_metrizable : TopologicalSpace.MetrizableSpace Shown := inferInstance
instance shown_second : SecondCountableTopology Shown := inferInstance

end CriticalFK.P1832
