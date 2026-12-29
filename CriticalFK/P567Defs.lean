import CriticalFK.P567Caps
import CriticalFK.P569Change
import CriticalFK.P568Defs
import CriticalFK.S16DefsGaussianSamplers

/-! P567: the interfaces between the parts of Lemma 9.6 (pp.161--167). Shell coordinates: a shell s puts w at
s.center + s.radius * w. A compartment of the shell c is a small shell inside its ring, with the label raised by the offset m. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

abbrev FieldPair := PlaneField × S10.AuxiliaryField
abbrev Chart := prototypeChart.1

/-- The law of the two fields of the ordinary experiment. -/
def fieldLaw {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) : Measure FieldPair :=
  (ordinaryFieldLaw x).map (ordinaryFields x)

/-! ### The reference measure of the fields -/

/-- The critical sphere with three marks and Lebesgue height t, weight e^{2t}: exactly quasi-invariant under smooth shifts
which vanish near the marks. -/
def refFields : Measure FieldPair :=
  ((((ST2.Pcrit : Measure ST2.State).prod ((volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (2*t)))).map
    fun p => shift (ST2.localField 2 p.1.1) p.2)).prod S10.auxiliaryLaw

/-- (h, f) in the Dirichlet product with factor 1/(2π). -/
def pairing (f : ℂ → ℝ) (h : PlaneField) : ℝ := h (asTest ⊤ fun z => -(S16.laplace f z) / (2 * Real.pi))

/-- Cameron--Martin for the reference measure: a smooth shift with compact support off the marks 0 and 1. -/
def ShiftFormula : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → (0:ℂ) ∉ tsupport f → (1:ℂ) ∉ tsupport f →
    refFields.map (S16.changedFields f) = refFields.withDensity fun F => S16.gaussianLikelihood (S16.shiftEnergy f) (pairing f F.1)

/-- The law of limit and height, with an explicit density: u is the length of the marked loop on the surface of height t,
in units of the perimeter scale. -/
def PalmFormula {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) : Prop :=
  ∃ b p c κ : ℝ, 0 < c ∧ 0 < κ ∧ x.law.map (fun ω => (x.limit ω, x.height ω)) =
    ((S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}).prod (volume : Measure ℝ)).withDensity fun z =>
      let u := κ * S09.intrinsicLength z.1.1.1.1 z.1.2.1 * Real.exp z.2
      ENNReal.ofReal (c * Real.exp (b * z.2) * u ^ p * Real.exp (-u - u⁻¹))

/-- Holes and tubes of a recipe in shell coordinates. -/
abbrev RecipeOK (r : S18.Recipe) : Prop :=
  r.Supported (Metric.closedBall 0 (shellGeometry.inner - shellGeometry.clearance)) (Metric.ball 0 2)

/-- The enlarged closed disk of the shell avoids the marks. -/
def Safe (c : S15.GridCode) : Prop :=
  MarkFree (Metric.closedBall (actualShell c).center (shellGeometry.enlargement * (actualShell c).radius))

/-- The field law has a density against `refFields` which falls at most by 2 under every small recipe, off small probability. -/
def FieldStable {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) : Prop :=
  fieldLaw x ≪ refFields ∧ refFields ≪ fieldLaw x ∧ SigmaFinite refFields ∧
  ∀ r : S18.Recipe, RecipeOK r → ∀ K : Set ℂ, MarkFree K → ∀ a : ℝ, 0 < a →
    ∃ G : ℕ → Set FieldPair, (∀ N, MeasurableSet (G N)) ∧
      Tendsto (fun N => fieldLaw x (G N)ᶜ) atTop (𝓝 0) ∧
      ∀ (N : ℕ) (c : S15.GridCode), (actualShell c).center ∈ K → (actualShell c).radius ≤ Real.exp (-a * N) →
        ∀ᵐ F ∂(fieldLaw x).restrict (G N), Safe c ∧ (fieldLaw x).rnDeriv refFields F ≤
          2 * (fieldLaw x).rnDeriv refFields (S16.changedFields (r.placed (actualShell c)) F)

/-! ### Profiles in a region, kernels, transports -/

/-- The point w in the coordinates of the shell s. -/
def place (s : S15.Shell) (w : ℂ) : ℂ := s.center + s.radius * w

/-- A set in shell coordinates, as a set of points of the chart. -/
def placed (s : S15.Shell) (A : Set ℂ) : Set Chart := Subtype.val ⁻¹' (place s '' A)

/-- All profiles (offset 0) with support in V. -/
def profilesIn {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (V : Set ℂ) (ω : OrdinaryFieldSample Ω) :
    PassageProfiles :=
  ((fun q => (ordinaryProfiles x ξ 0 ω.1).1 (supportCoordinate V q)),
    fun q => (ordinaryProfiles x ξ 0 ω.1).2 (supportCoordinate V q))

/-- The open ring between the hole and the enlarged disk. -/
def ring : Set ℂ := {w | 3/4 < ‖w‖ ∧ ‖w‖ < 4}

/-- A protected region of a recipe: there the recipe is the constant b. -/
def Plateau (r : S18.Recipe) (W : Set ℂ) (b : ℝ) : Prop :=
  IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ ring ∧ S16.ConstantNear (closure W) r.shift b

/-- Given the fields F + f the profiles of the hole, of the exterior and of the plateau are independent; the first two
have the law given F, the last one has the law given F + b. -/
def RegionKernels {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∀ c, Safe c → ∀ (r : S18.Recipe) (W : Set ℂ) (b : ℝ), RecipeOK r → Plateau r W b → ∀ᵐ F ∂fieldLaw x,
    (ordinaryGivenFields x (S16.changedFields (r.placed (actualShell c)) F)).map
        (fun ω => (supportedPair x ξ (actualShell c) ω, profilesIn x ξ (place (actualShell c) '' W) ω)) =
      ((ordinaryGivenFields x F).map (supportedPair x ξ (actualShell c))).prod
        ((ordinaryGivenFields x (shift F.1 b, F.2)).map (profilesIn x ξ (place (actualShell c) '' W)))

/-- The finite list of recipes; each one copies the profiles of one proposal into its region. -/
structure Layout where
  count : ℕ
  recipe : Fin (count+1) → S18.Recipe
  slot : Fin (count+1) → ℕ
  height : Fin (count+1) → ℚ
  region : Fin (count+1) → Set ℂ

def Layout.Admissible (L : Layout) : Prop :=
  ∀ a, RecipeOK (L.recipe a) ∧ Plateau (L.recipe a) (L.region a) (L.height a)

/-- Reference measure and transports for a list of recipes, before any success event is chosen. -/
def HasTransport {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (L : Layout) : Prop :=
  ∃ (ref : Measure (OrdinaryProposalSample Ω))
    (T : S15.GridCode → Fin (L.count+1) → Kernel (OrdinaryProposalSample Ω) (OrdinaryProposalSample Ω)),
    let μ := ordinaryProposalLaw x
    (SigmaFinite ref ∧ μ ≪ ref ∧ ref ≪ μ) ∧ (∀ c a, IsMarkovKernel (T c a)) ∧
    (∀ M : ℝ, ∃ Λ : ℝ≥0, 0 < Λ ∧ ∀ c, Safe c → ∀ a (S : Set (OrdinaryProposalSample Ω)), MeasurableSet S →
      (∀ᵐ ω ∂μ, ω ∈ S → pairing ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1).1 ≤ M) →
      (ref.restrict S).bind (T c a) ≤ (Λ : ℝ≥0∞) • ref) ∧
    (∀ c, Safe c → ∀ a, ∀ᵐ ω ∂μ, ∀ᵐ ω' ∂T c a ω,
      ordinaryFields x ω'.1 = S16.changedFields ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1) ∧
      supportedPair x ξ (actualShell c) ω'.1 = supportedPair x ξ (actualShell c) ω.1 ∧
      profilesIn x ξ (place (actualShell c) '' L.region a) ω'.1 =
        profilesIn x ξ (place (actualShell c) '' L.region a) (ω.2 (c, L.slot a, L.height a))) ∧
    ∀ K : Set ℂ, MarkFree K → ∀ a : ℝ, 0 < a → ∃ G : ℕ → Set (OrdinaryProposalSample Ω),
      (∀ N, MeasurableSet (G N)) ∧ Tendsto (fun N => μ (G N)ᶜ) atTop (𝓝 0) ∧
      ∀ (N : ℕ) c, (actualShell c).center ∈ K → (actualShell c).radius ≤ Real.exp (-a * N) →
        ∀ b, ∀ᵐ ω ∂μ.restrict (G N), ∀ᵐ ω' ∂T c b ω, μ.rnDeriv ref ω ≤ 2 * μ.rnDeriv ref ω'

/-! ### Shortcuts in a compartment -/

/-- Finite cap geometry around a shortcut, in shell coordinates: V is a slim convex neighbourhood of the rectangles of the
bin, and one ball around each end sticks out of V. There the lowered tube of a recipe reaches the ball; on V itself the
recipe is constant, so balls inside V would be out of reach. -/
structure CapShape where
  bins : ℕ
  corridor : ℝ
  rad : ℝ
  V : Fin bins → Set ℂ
  tip : Fin bins → Fin 2 → ℂ

def CapShape.Geometry (r : CapShape) : Prop :=
  0 < r.bins ∧ 0 < r.corridor ∧ 0 < r.rad ∧ ∀ k, IsOpen (r.V k) ∧ Convex ℝ (r.V k) ∧ IsCompact (closure (r.V k)) ∧
    closure (r.V k) ⊆ ring ∧ (∀ j, Metric.closedBall (r.tip k j) (2 * r.rad) ⊆ ring ∧
      (Metric.ball (r.tip k j) r.rad \ closure (r.V k)).Nonempty) ∧
    Disjoint (Metric.closedBall (r.tip k 0) (2 * r.rad)) (Metric.closedBall (r.tip k 1) (2 * r.rad))

/-- The metric part of a shortcut of the shell s from p to q in the unit u: the distance is between a u and A u, the corridor
V joins the ends at cost `corridor` u, and the ends are joined to their balls at cost e u. -/
def MetricFit (r : CapShape) (a A e : ℝ) (s : S15.Shell) (k : Fin r.bins) (m : P02.Distance Chart) (u : ℝ)
    (p q : Chart) : Prop :=
  p ∈ placed s (Metric.ball (r.tip k 0) r.rad) ∧ q ∈ placed s (Metric.ball (r.tip k 1) r.rad) ∧
  ENNReal.ofReal (a * u) ≤ P02.internalDistance m (placed s ring) p q ∧
  P02.internalDistance m (placed s ring) p q ≤ ENNReal.ofReal (A * u) ∧
  P02.internalDistance m (placed s (r.V k)) p q ≤ ENNReal.ofReal (r.corridor * u) ∧
  ∀ j : Fin 2, ∀ z ∈ placed s (Metric.ball (r.tip k j) r.rad),
    P02.internalDistance m (placed s (Metric.ball (r.tip k j) (2 * r.rad))) z (![p, q] j) ≤ ENNReal.ofReal (e * u)

/-- A shortcut with factor c₁ in the shell s, of the maps of the sample itself (offset 0). -/
def PlacedShortcut {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (c₁ : ℝ≥0)
    (r : CapShape) (a A e : ℝ) (s : S15.Shell) (k : Fin r.bins) (ω : OrdinaryFieldSample Ω) : Prop :=
  ∃ p q : Chart, MetricFit r a A e s k (P569.fieldMetric ξ D (x.field ω.1)) (S18.weight ξ.val s.label) p q ∧
    ∃ (K : Set Chart) (t : ℝ≥0), K ⊆ placed s (r.V k) ∧
      S17.ProtectedCertificate (x.passage ξ.val 0) ω.1 K p q t ∧
      (t : ℝ≥0∞) ≤ c₁ * P02.internalDistance (P569.fieldMetric ξ D (x.field ω.1)) (placed s ring) p q

/-- The window of a compartment. In the prototype place it is the ball of radius 8 around 10, without the marks 0 and 1. -/
def nest : Window := ⟨Metric.ball 0 8, Metric.isOpen_ball⟩

/-- At the label l there is ONE local law χ of success, the same in every mark-free place, with mean at least p in the
prototype place; success gives a shortcut. -/
def Able {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (c₁ : ℝ≥0)
    (r : CapShape) (a A e p : ℝ) (l : ℤ) : Prop :=
  ∃ χ : S15.LocalPair nest → ℝ≥0∞, Measurable χ ∧ (∀ v, χ v ≤ 1) ∧
    ENNReal.ofReal p ≤ ∫⁻ F, χ (S15.zoomPair nest 10 1 0 F.1 F.2) ∂fieldLaw x ∧
    ∀ s : S15.Shell, 0 < s.radius → s.label = l → MarkFree (Metric.closedBall s.center (8 * s.radius)) →
      ∃ E : Fin r.bins → Set (OrdinaryFieldSample Ω), (∀ k, MeasurableSet (E k)) ∧
        (∀ᵐ F ∂fieldLaw x, ordinaryGivenFields x F (⋃ k, E k) =
          χ (S15.zoomPair nest s.center s.radius (l * Real.log 2) F.1 F.2)) ∧
        ∀ k, ∀ ω ∈ E k, PlacedShortcut x ξ D c₁ r a A e s k ω

/-- What the maps show near the prototype ring at offset i: fields in the ball of radius 5, profiles in the ball of radius 4. -/
def nearRead {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    S15.LocalPair ⟨Metric.ball 10 5, Metric.isOpen_ball⟩ × PassageProfiles :=
  (S16.localFields ⟨Metric.ball 10 5, Metric.isOpen_ball⟩ (ordinaryFields x ω),
    (fun q => (ordinaryProfiles x ξ i ω.1).1 (supportCoordinate (Metric.closedBall 10 4) q)),
    fun q => (ordinaryProfiles x ξ i ω.1).2 (supportCoordinate (Metric.closedBall 10 4) q))

/-- A whole wall separates the prototype ring from the three marks. -/
def smallWall : Set FieldPair :=
  {F | ∃ wall side, S16.WholeWallAround F (Metric.closedBall 10 5) ⟨Metric.ball 10 8, Metric.isOpen_ball⟩ wall side}

/-- Events near the prototype ring keep a positive probability on `smallWall`, uniformly in the offset and in the event. -/
def SmallWalls {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ p' : ℝ, 0 < p' ∧ ∀ (i : ℤ) (E : Set (S15.LocalPair ⟨Metric.ball 10 5, Metric.isOpen_ball⟩ × PassageProfiles)),
    MeasurableSet E → ENNReal.ofReal p ≤ ordinaryFieldLaw x (nearRead x ξ i ⁻¹' E) →
      ENNReal.ofReal p' ≤ ordinaryFieldLaw x (nearRead x ξ i ⁻¹' E ∩ ordinaryFields x ⁻¹' smallWall)

/-! ### Compartments and the effect of the recipes on the metric -/

/-- M disjoint compartments of relative size s in the middle of the ring. -/
def Packed {M : ℕ} (z : Fin M → ℂ) (s : ℝ) : Prop :=
  0 < M ∧ 0 < s ∧ (∀ j, Metric.closedBall (z j) (8 * s) ⊆ {w | 5/4 < ‖w‖ ∧ ‖w‖ < 7/4}) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.closedBall (z i) (8 * s)) (Metric.closedBall (z j) (8 * s))

/-- The compartment (z,s) of the shell c, label raised by m. -/
def sub (c : S15.Shell) (z : ℂ) (s : ℝ) (m : ℕ) : S15.Shell := ⟨place c z, c.radius * s, c.label + m, c.level⟩

/-- The fields in the ring of the shell c, normalized by its label. -/
def zoom (c : S15.GridCode) (F : FieldPair) : S15.LocalPair shellWindow :=
  S15.zoomPair shellWindow (actualShell c).center (actualShell c).radius ((actualShell c).label * Real.log 2) F.1 F.2

def disk (c : S15.GridCode) : Set Chart := {z | z.1 ∈ S15.enlargedDisk shellGeometry (actualShell c)}

/-- Some shortest path of the metric m from p₀ to p₁ in V visits the hole. -/
def Visits (m : P02.Distance Chart) (c : S15.GridCode) (V : Set Chart) (p₀ p₁ : Chart) : Prop :=
  ∃ (L : ℝ) (γ : C(ℝ, Chart)), S18.ArcGeodesic m V p₀ p₁ L γ ∧
    ∃ t ∈ Icc 0 L, (γ t).1 ∈ S15.shellHole shellGeometry (actualShell c)

/-- Every shortest path of m' from p₀ to p₁ in V has an interval of length at most B u which joins a point near p to a point
near q (or backwards), is at least as long as d - 4 e u, and spends time a' u / 2 in the disk. -/
def Crosses (m' : P02.Distance Chart) (dk V : Set Chart) (p₀ p₁ p q : Chart) (d : ℝ≥0∞) (B a' e u : ℝ) : Prop :=
  ∀ (L : ℝ) (γ : C(ℝ, Chart)), S18.ArcGeodesic m' V p₀ p₁ L γ →
    ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ L ∧ t - s ≤ B * u ∧ d ≤ ENNReal.ofReal (t - s + 4 * e * u) ∧
      ENNReal.ofReal (a' * u / 2) ≤ volume (Icc s t ∩ γ ⁻¹' dk) ∧
      ∃ v w : Chart, ((v = p ∧ w = q) ∨ (v = q ∧ w = p)) ∧
        P02.internalDistance m' dk (γ s) v ≤ ENNReal.ofReal (2 * e * u) ∧
        P02.internalDistance m' dk w (γ t) ≤ ENNReal.ofReal (2 * e * u)

/-- The recipes work on the event `Reg` of the fields in the ring: likelihood, diameter, and for all anchors a choice of
the recipe by the fields and by one successful proposal (compartment j, height b, bin k), after which all shortest paths cross. -/
def Works {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (r : CapShape)
    (a A e : ℝ) {M : ℕ} (z : Fin M → ℂ) (s : ℝ) (m : ℕ) (B a' dm : ℝ) (H : Finset ℚ)
    (L : Layout) (comp : Fin (L.count+1) → Fin M) (bin : Fin (L.count+1) → Fin r.bins)
    (Reg : Set (S15.LocalPair shellWindow)) (M₀ : ℝ) : Prop :=
  ∀ c, Safe c →
    (∀ᵐ F ∂fieldLaw x, zoom c F ∈ Reg → ∀ α, pairing ((L.recipe α).placed (actualShell c)) F.1 ≤ M₀) ∧
    (∀ᵐ F ∂fieldLaw x, zoom c F ∈ Reg → ∀ p q : Chart, dist p.1 (actualShell c).center = 2 * (actualShell c).radius →
      dist q.1 (actualShell c).center = 2 * (actualShell c).radius →
      P02.internalDistance (P569.fieldMetric ξ D F.1)
        {w | shellGeometry.inner * (actualShell c).radius < dist w.1 (actualShell c).center ∧
          dist w.1 (actualShell c).center < shellGeometry.enlargement * (actualShell c).radius} p q ≤
        ENNReal.ofReal (dm * S18.weight ξ.val (actualShell c).label)) ∧
    ∀ (V : Set Chart) (p₀ p₁ : Chart), IsOpen V → disk c ⊆ V → p₀ ∉ disk c → p₁ ∉ disk c →
      ∃ pick : FieldPair → Fin M → ℚ → Fin r.bins → Fin (L.count+1), (∀ j b k, Measurable fun F => pick F j b k) ∧
        ∀ᵐ F ∂fieldLaw x, zoom c F ∈ Reg → Visits (P569.fieldMetric ξ D F.1) c V p₀ p₁ →
          ∀ j, ∀ b ∈ H, ∀ k, ∀ p q : Chart,
            let u := S18.weight ξ.val ((actualShell c).label + m)
            let S := sub (actualShell c) (z j) s m
            let α := pick F j b k
            MetricFit r a A e S k (P569.fieldMetric ξ D (shift F.1 b)) u p q →
            comp α = j ∧ L.height α = b ∧ bin α = k ∧
              Crosses (P569.fieldMetric ξ D (F.1 + regular ⊤ ((L.recipe α).placed (actualShell c)))) (disk c) V p₀ p₁ p q
                (P02.internalDistance (P569.fieldMetric ξ D (shift F.1 b)) (placed S ring) p q) B a' e u

end CriticalFK.P567
