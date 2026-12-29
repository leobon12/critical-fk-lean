import CriticalFK.I01DefsActualShells

/-! The visits of the reference geodesic (task I02), pp.167--170. The input law and the output law are BOTH the
full ordinary law with the proposals; the slab of the witness is part of the event. A normalized slab law would put
a factor that depends on eta into the constant Λ. Order: (system, grid), eta, witness, errors, N. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01
variable {Ω : Type} [MeasurableSpace Ω]

/-- The finite upper factor C as a real number. -/
def upperReal (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) : ℝ := ((x.comparison ξ D).C 0).toReal

/-- The witness of (9.9) for the tolerance min(η₀, C/2), so that every η₀ > 0 is admissible. -/
def visitChoice (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) : OrdinaryWitnessChoice :=
  ordinaryWitnessChoice x ξ D (upperReal x ξ D) (min η₀ (upperReal x ξ D / 2))

abbrev visitWitness (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) :
    S18.Witness prototypeChart.1 := (visitChoice x ξ D η₀).2.1

/-- Fields, metric and offset-zero passages of the first coordinate. -/
abbrev visitPassage (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) := (ordinaryProposalExtension x).passage ξ.val 0
abbrev visitMetric (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric)
    (ω : OrdinaryProposalSample Ω) : P02.Distance prototypeChart.1 := x.metric ξ D ω.1.1

/-- E of (9.9) with the height slab. -/
def visitEvent (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) :
    Set (OrdinaryProposalSample Ω) :=
  (visitWitness x ξ D η₀).event (visitPassage x ξ) (visitMetric x ξ D) (upperReal x ξ D) (visitChoice x ξ D η₀).1 ∩
    {ω | |x.height ω.1.1| ≤ ((visitChoice x ξ D η₀).2.2 : ℝ)}

/-- The inequalities of E with the additive error e, as they pass to an output. -/
def relaxedEvent (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ e : ℝ) :
    Set (OrdinaryProposalSample Ω) :=
  let v := visitWitness x ξ D η₀
  let C := upperReal x ξ D
  {ω | ENNReal.ofReal v.A ≤ v.length (visitMetric x ξ D ω) + ENNReal.ofReal e ∧
    v.length (visitMetric x ξ D ω) ≤ ENNReal.ofReal (v.A₁ + e) ∧
    (∀ p ∈ ({v.p₀, v.p₁} : Set prototypeChart.1), ENNReal.ofReal v.s₀ * v.length (visitMetric x ξ D ω) ≤
      v.exit (visitMetric x ξ D ω) p + ENNReal.ofReal ((1 + v.s₀) * e)) ∧
    ENNReal.ofReal (C - (visitChoice x ξ D η₀).1) * v.length (visitMetric x ξ D ω) ≤
      S17.F_U (visitPassage x ξ) ω v.U v.p₀ v.p₁ + ENNReal.ofReal ((1 + C) * e) ∧
    |x.height ω.1.1| ≤ ((visitChoice x ξ D η₀).2.2 : ℝ) + e}

/-- The middle half of the reference geodesic meets the hole of the shell c. -/
def visitedHole (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (c : S15.GridCode) :
    Set (OrdinaryProposalSample Ω) :=
  let v := visitWitness x ξ D η₀
  {ω | ∃ t ∈ Icc ((v.length (visitMetric x ξ D ω)).toReal / 4) (3 * (v.length (visitMetric x ξ D ω)).toReal / 4),
    (ordinaryGeodesic x ξ D v (upperReal x ξ D) (visitChoice x ξ D η₀).1 ω.1.1 t).1 ∈
      S15.shellHole shellGeometry (actualShell c)}

/-- One measurable choice of the recipe for the anchors of the witness (L9.6 gives its existence). -/
def visitRecipe (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (c : S15.GridCode) :
    OrdinaryProposalSample Ω → Fin ((modification x ξ D).1.count + 1) :=
  let v := visitWitness x ξ D η₀
  if h : ∃ pick, ShellEffect x ξ D (modification x ξ D).1 (upperReal x ξ D) c v.W v.p₀ v.p₁ pick
  then h.choose else fun _ => 0

/-- A successful aligned shell, visited, with the recipe a. -/
def visitHit (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (c : S15.GridCode) (a : ℕ) :
    Set (OrdinaryProposalSample Ω) :=
  goodShell x (modification x ξ D).1 (modification x ξ D).2 c ∩ visitedHole x ξ D η₀ c ∩
    {ω | (visitRecipe x ξ D η₀ c ω : ℕ) = a}

/-- Necessary properties of an output: relaxed event, unchanged alignment, and a minimizing path in K that has the
saving and the time in the enlarged disk. The recipe and the input are not mentioned. -/
def visitEligible (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ e : ℝ) (c : S15.GridCode) :
    Set (OrdinaryProposalSample Ω) :=
  let v := visitWitness x ξ D η₀
  let y := (modification x ξ D).1
  let u := S18.weight ξ.val ((actualShell c).label + y.offset)
  {ω | ω ∈ relaxedEvent x ξ D η₀ e ∧ ordinaryFields x ω.1 ∈ (modification x ξ D).2.aligned c ∧
    ∃ (L : ℝ) (γ : C(ℝ, prototypeChart.1)), S18.ArcGeodesic (visitMetric x ξ D ω) v.W v.p₀ v.p₁ L γ ∧
      range γ ⊆ v.K ∧ ∃ s t : ℝ, S18.GainInterval (visitPassage x ξ) ω v.U
        {z | z.1 ∈ S15.enlargedDisk shellGeometry (actualShell c)} γ L (upperReal x ξ D) y.saving u
        ((y.chamber + 12 * y.error) * u) y.length s t}

abbrev VisitEntry := S15.GridCode × ℕ
def entryOf (e : ℕ) : VisitEntry := (Encodable.decode (α := VisitEntry) e).getD ((0,0,0,0),0)
theorem entryOf_encode (a : VisitEntry) : entryOf (Encodable.encode a) = a := by
  rw [entryOf, Encodable.encodek]; rfl

/-- Errors ε_N and input restrictions G_N, chosen after the witness. -/
abbrev VisitErrors (Ω : Type) := (ℕ → ℝ) × (ℕ → Set (OrdinaryProposalSample Ω))

/-- The owner's visit record. All events are measurable subsets of the raw ones. -/
def visitsWith (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (r : VisitErrors Ω) :
    S18.VisitInput (OrdinaryProposalSample Ω) where
  inputLaw := ordinaryProposalLaw x
  outputLaw := ordinaryProposalLaw x
  event := measurableCore (ordinaryProposalLaw x) (visitEvent x ξ D η₀)
  relaxed N := measurableCore (ordinaryProposalLaw x) (relaxedEvent x ξ D η₀ (r.1 N))
  entries N := (((modification x ξ D).2.codes N) ×ˢ
    Finset.range ((modification x ξ D).1.count + 1)).image Encodable.encode
  label _ e := (actualShell (entryOf e).1).label
  hit N e := measurableCore (ordinaryProposalLaw x) (visitHit x ξ D η₀ (entryOf e).1 (entryOf e).2) ∩ r.2 N
  eligible N e := measurableCore (ordinaryProposalLaw x) (visitEligible x ξ D η₀ (r.1 N) (entryOf e).1) ∩
    measurableCore (ordinaryProposalLaw x) (relaxedEvent x ξ D η₀ (r.1 N))
  ξ := ξ.val
  A := (visitWitness x ξ D η₀).A
  η := (visitChoice x ξ D η₀).1

/-- The transport of one entry is the kernel of its recipe. -/
def visitTransport (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (e : ℕ) :
    Kernel (OrdinaryProposalSample Ω) (OrdinaryProposalSample Ω) :=
  (modification x ξ D).1.transport (entryOf e).1 (Fin.ofNat _ (entryOf e).2)

/-- U9.5c for the actual hits: a common error ε_N → 0 and restrictions G_N of probability tending to one, such that
on every restricted hit (1) the enlarged disk is in U and avoids both anchors, (2) lengths, exits and certificates of
the output differ by at most ε_N and the output is in the relaxed event, (3) a minimizing path of the output exists in
K, (4) the density against the reference measure drops at most by the factor 2. -/
def VisitErrorSpec (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) (r : VisitErrors Ω) : Prop :=
  let v := visitWitness x ξ D η₀
  let i := visitsWith x ξ D η₀ r
  let d := visitMetric x ξ D
  let φ := (ordinaryProposalLaw x).rnDeriv (modification x ξ D).1.reference
  (∀ N, 0 ≤ r.1 N ∧ MeasurableSet (r.2 N)) ∧ Antitone r.1 ∧ Tendsto r.1 atTop (𝓝 0) ∧
  Tendsto (fun N => ordinaryProposalLaw x (r.2 N)ᶜ) atTop (𝓝 0) ∧
  (∀ N, ∀ e ∈ i.entries N, ∀ᵐ ω ∂(ordinaryProposalLaw x).restrict (i.event ∩ i.hit N e),
    ((∀ z : prototypeChart.1, z.1 ∈ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1) → z ∈ v.U) ∧
      v.p₀.1 ∉ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1) ∧
      v.p₁.1 ∉ S15.enlargedDisk shellGeometry (actualShell (entryOf e).1)) ∧
    ∀ᵐ ω' ∂visitTransport x ξ D e ω,
      (v.length (d ω) < ∞ ∧ v.length (d ω') < ∞ ∧
        |(v.length (d ω')).toReal - (v.length (d ω)).toReal| ≤ r.1 N) ∧
      (∀ p ∈ ({v.p₀, v.p₁} : Set prototypeChart.1), v.exit (d ω) p < ∞ ∧ v.exit (d ω') p < ∞ ∧
        |(v.exit (d ω') p).toReal - (v.exit (d ω) p).toReal| ≤ r.1 N) ∧
      S17.F_U (visitPassage x ξ) ω v.U v.p₀ v.p₁ ≤
        S17.F_U (visitPassage x ξ) ω' v.U v.p₀ v.p₁ + ENNReal.ofReal (r.1 N) ∧
      ω' ∈ i.relaxed N ∧
      (∃ (L : ℝ) (γ : C(ℝ, prototypeChart.1)), S18.ArcGeodesic (d ω') v.W v.p₀ v.p₁ L γ ∧ range γ ⊆ v.K) ∧
      φ ω ≤ 2 * φ ω') ∧
  Tendsto (fun N => ordinaryProposalLaw x (i.relaxed N)) atTop (𝓝 (ordinaryProposalLaw x i.event))

def visitErrors (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) : VisitErrors Ω :=
  if h : ∃ r, VisitErrorSpec x ξ D η₀ r then h.choose else (fun _ => 0, fun _ => ∅)

/-- The family of S18.E9_10, U9_5b and E9_11; the parameter is the tolerance η₀. -/
def visitFamily (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) :
    S18.VisitInput (OrdinaryProposalSample Ω) := visitsWith x ξ D η₀ (visitErrors x ξ D η₀)

/-- Retained vector of one entry: fields and profiles in the hole and outside the enlarged disk, jointly. -/
abbrev VisitRetained := RetainedOrdinary (innerWindow shellGeometry) × RetainedOrdinary (exteriorWindow shellGeometry)

def visitRetained (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (_η₀ : ℝ) (_N e : ℕ) (ω : OrdinaryProposalSample Ω) :
    VisitRetained := supportedPair x ξ.val (actualShell (entryOf e).1) ω.1

/-- The local field modulo the period is standard Borel (same proof as for the whole plane). -/
theorem localAuxiliary_standard (U : Window) (h : (points U).Nonempty) :
    StandardBorelSpace (S10.LocalAuxiliaryField U) := by
  have := LQGMetric.standardBorelSpace_distOn U
  have : Fact (points U).Nonempty := ⟨h⟩
  exact IGBlueprint.Lib.N72_0Fin.Vis.std_of_code (c := fun g : ModField U S10.commonPeriod => (g.rep : Fld U))
    (IGBlueprint.Lib.N21_2Fin.measurable_rep S10.commonPeriod_pos) (IGBlueprint.Lib.N21_2Fin.measurable_reduce _)
    (IGBlueprint.Lib.N21_2Fin.reduce_rep S10.commonPeriod_pos)

theorem retainedOrdinary_standard (U : Window) (h : (points U).Nonempty) :
    StandardBorelSpace (RetainedOrdinary U) := by
  have := LQGMetric.standardBorelSpace_distOn U
  have := localAuxiliary_standard U h
  infer_instance

instance visitRetained_standard : StandardBorelSpace VisitRetained := by
  have := retainedOrdinary_standard (innerWindow shellGeometry) ⟨0, by
    show (0:ℂ) ∈ Metric.ball (0:ℂ) _
    norm_num [shellGeometry]⟩
  have := retainedOrdinary_standard (exteriorWindow shellGeometry) ⟨5, by
    show (5:ℂ) ∈ (Metric.closedBall (0:ℂ) _)ᶜ
    norm_num [shellGeometry]⟩
  infer_instance

theorem visitErrors_spec {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {η₀ : ℝ}
    (h : ∃ r, VisitErrorSpec x ξ D η₀ r) : VisitErrorSpec x ξ D η₀ (visitErrors x ξ D η₀) := by
  rw [visitErrors, dif_pos h]; exact h.choose_spec

end CriticalFK.I01
