import CriticalFK.P567Defs
import CriticalFK.I01StatementsActualConversion

/-! H20: repaired interfaces of Lemma 9.6. The caps of a shortcut live at a small scale t inside the window `nest`, so that a
whole wall fits between the caps and the boundary of the window (large buffer of p.162). Texts of P567Defs with
`ring` replaced by `band r.scale`; everything else is taken from P567. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H20
open I01 P567

/-- The ring of the caps at scale t. For t = 1 this is `P567.ring`. -/
def band (t : ℝ) : Set ℂ := {w | 3/4 * t < ‖w‖ ∧ ‖w‖ < 4 * t}

theorem band_one : band 1 = ring := by
  ext w; simp [band, ring]

/-- Finite cap geometry around a shortcut, in shell coordinates: V is a slim convex neighbourhood of the rectangles of the
bin, and one ball around each end sticks out of V. There the lowered tube of a recipe reaches the ball; on V itself the
recipe is constant, so balls inside V would be out of reach. -/
structure CapShape where
  bins : ℕ
  /-- The caps live in `band scale`; the wall is asked for at scale 1. -/
  scale : ℝ
  corridor : ℝ
  rad : ℝ
  /-- Radius of the larger ball in which the ends are joined to their balls; its ratio to `rad` is not fixed. -/
  wide : ℝ
  V : Fin bins → Set ℂ
  tip : Fin bins → Fin 2 → ℂ

def CapShape.Geometry (r : CapShape) : Prop :=
  (0 < r.bins ∧ 0 < r.scale ∧ r.scale ≤ 1) ∧ 0 < r.corridor ∧ (0 < r.rad ∧ r.rad ≤ r.wide) ∧ ∀ k, IsOpen (r.V k) ∧ Convex ℝ (r.V k) ∧ IsCompact (closure (r.V k)) ∧
    closure (r.V k) ⊆ band r.scale ∧ (∀ j, Metric.closedBall (r.tip k j) r.wide ⊆ band r.scale ∧
      (Metric.ball (r.tip k j) r.rad \ closure (r.V k)).Nonempty) ∧
    Disjoint (Metric.closedBall (r.tip k 0) r.wide) (Metric.closedBall (r.tip k 1) r.wide)

/-- The metric part of a shortcut of the shell s from p to q in the unit u: the distance is between a u and A u, the corridor
V joins the ends at cost `corridor` u, and the ends are joined to their balls at cost e u. -/
def MetricFit (r : CapShape) (a A e : ℝ) (s : S15.Shell) (k : Fin r.bins) (m : P02.Distance Chart) (u : ℝ)
    (p q : Chart) : Prop :=
  p ∈ placed s (Metric.ball (r.tip k 0) r.rad) ∧ q ∈ placed s (Metric.ball (r.tip k 1) r.rad) ∧
  ENNReal.ofReal (a * u) ≤ P02.internalDistance m (placed s (band r.scale)) p q ∧
  P02.internalDistance m (placed s (band r.scale)) p q ≤ ENNReal.ofReal (A * u) ∧
  P02.internalDistance m (placed s (r.V k)) p q ≤ ENNReal.ofReal (r.corridor * u) ∧
  ∀ j : Fin 2, ∀ z ∈ placed s (Metric.ball (r.tip k j) r.rad),
    P02.internalDistance m (placed s (Metric.ball (r.tip k j) r.wide)) z (![p, q] j) ≤ ENNReal.ofReal (e * u)

/-- A shortcut with factor c₁ in the shell s, of the maps of the sample itself (offset 0). -/
def PlacedShortcut {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (c₁ : ℝ≥0)
    (r : CapShape) (a A e : ℝ) (s : S15.Shell) (k : Fin r.bins) (ω : OrdinaryFieldSample Ω) : Prop :=
  ∃ p q : Chart, MetricFit r a A e s k (P569.fieldMetric ξ D (x.field ω.1)) (S18.weight ξ.val s.label) p q ∧
    ∃ (K : Set Chart) (t : ℝ≥0), K ⊆ placed s (r.V k) ∧
      S17.ProtectedCertificate (x.passage ξ.val 0) ω.1 K p q t ∧
      (t : ℝ≥0∞) ≤ c₁ * P02.internalDistance (P569.fieldMetric ξ D (x.field ω.1)) (placed s (band r.scale)) p q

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

/-! ### The wall statement -/

/-- The near read of the prototype place, seen at the small place w ↦ 10 + t (w - 10); no additional height. -/
def smallRead {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (t : ℝ) (ω : OrdinaryFieldSample Ω) :
    S15.LocalPair ⟨Metric.ball 10 5, Metric.isOpen_ball⟩ × PassageProfiles :=
  (S16.localFields ⟨Metric.ball 10 5, Metric.isOpen_ball⟩ (zoomFields (10 - 10 * t) t 0 (ordinaryFields x ω)),
    (fun q => movedTest (10 - 10 * t) t (ordinaryProfiles x ξ i ω.1).1 (supportCoordinate (Metric.closedBall 10 4) q)),
    fun q => movedTest (10 - 10 * t) t (ordinaryProfiles x ξ i ω.1).2 (supportCoordinate (Metric.closedBall 10 4) q))

/-- A whole wall separates the small place from the three marks, inside the ball of radius 8 around 10. -/
def smallPlaceWall (t : ℝ) : Set FieldPair :=
  {F | ∃ wall side, S16.WholeWallAround F (Metric.closedBall 10 (5 * t)) ⟨Metric.ball 10 8, Metric.isOpen_ball⟩ wall side}

/-- Events near the prototype ring occur with positive probability at a small place inside a wall, uniformly in the offset and
in the event. The scale t depends on p only (in the paper: the large buffer R, p.162). -/
def SmallWalls {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ t p' : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < p' ∧
    ∀ (i : ℤ) (E : Set (S15.LocalPair ⟨Metric.ball 10 5, Metric.isOpen_ball⟩ × PassageProfiles)),
      MeasurableSet E → ENNReal.ofReal p ≤ ordinaryFieldLaw x (nearRead x ξ i ⁻¹' E) →
        ENNReal.ofReal p' ≤ ordinaryFieldLaw x (smallRead x ξ i t ⁻¹' E ∩ ordinaryFields x ⁻¹' smallPlaceWall t)

/-- The recipes work on the event `Reg` of the fields in the ring: likelihood, diameter, and for all anchors a choice of
the recipe by the fields and by one successful proposal (compartment j, height b, bin k), after which all shortest paths cross. -/
def Works {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (r : CapShape)
    (a A e : ℝ) {M : ℕ} (z : Fin M → ℂ) (s : ℝ) (m : ℕ) (B a' dm : ℝ) (H : Finset ℚ)
    (L : P567.Layout) (comp : Fin (L.count+1) → Fin M) (bin : Fin (L.count+1) → Fin r.bins)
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
                (P02.internalDistance (P569.fieldMetric ξ D (shift F.1 b)) (placed S (band r.scale)) p q) B a' e u

end CriticalFK.H20
