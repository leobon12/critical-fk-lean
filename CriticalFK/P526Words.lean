import CriticalFK.P526Diameter
import CriticalFK.P526Ident
import CriticalFK.P706Metric

/-! P526: words for the two comparisons away from the three marked points and at them. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P526
open I01

/-- The plane without the closed balls of radius `1/(m+1)` about the three marks `0, 1, ∞`. -/
def chartWindow (m : ℕ) : IGBlueprint.Window :=
  ⟨{z : ℂ | ∀ i : Fin 3, 1 / ((m:ℝ)+1) < dist (IGBlueprint.pt z) (ST2.standardMarks i)}, by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (OnePoint.continuous_coe.dist continuous_const)⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- Lower comparison for walks of original edges `P k 0, ..., P k (N k)` whose vertices stay at
distance `ρ` from the three marks. Darts name vertices; step `i` crosses the edge of `P k i`. -/
def LowerLocal (x : SpatialData Ω) (D : ST2.DGMetric) (c : ℝ≥0) (ω : Ω) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ r : ℕ → ℕ, StrictMono r → ∀ N : ℕ → ℕ,
    ∀ P : (k : ℕ) → ℕ → S19.FiniteDart (x.index (r k)),
    (∀ k, ∀ i < N k, S19.origin (samp x ω (r k)) (ST1.edgeFlip _ (P k i)) =
      S19.origin (samp x ω (r k)) (P k (i+1))) →
    (∀ k, ∀ i ≤ N k, ∀ e : Fin 3, ρ ≤ dist (loc x ω (r k) (P k i)) (ST2.standardMarks e)) →
    ∀ p q : ST1.Sphere, Tendsto (fun k => loc x ω (r k) (P k 0)) atTop (𝓝 p) →
      Tendsto (fun k => loc x ω (r k) (P k (N k))) atTop (𝓝 q) →
      ∀ B : ℝ, (∀ k, (N k : ℝ) / b (x.index (r k)) ≤ B) → (c : ℝ) * refd x D ω (p,q) ≤ B

/-- Between any two places of the completed sphere run almost shortest curves which avoid the
marks; their length is measured with the ordinary metric of one of the charts. -/
def ShortCurves (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (s : ST2.State) : Prop :=
  ∀ p q : ST1.Sphere, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ γ : C(unitInterval, chartWindow m),
    γ 0 ≠ γ 1 ∧ dist (IGBlueprint.pt (γ 0 : ℂ)) p < ε ∧ dist (IGBlueprint.pt (γ 1 : ℂ)) q < ε ∧
    P02.curveLength (S02.localMetric ξ D (chartWindow m)
      (IGBlueprint.restrictField (chartWindow m) (ST2.localField 2 s.1))) γ ≤
        ENNReal.ofReal (ST2.criticalMetric D s.1 (p,q) + ε)

theorem chartWindow_closure (m : ℕ) {z : ℂ} (hz : z ∈ closure (chartWindow m : Set ℂ)) (i : Fin 3) :
    1 / ((m:ℝ)+1) ≤ dist (IGBlueprint.pt z) (ST2.standardMarks i) := by
  have hc : IsClosed {z : ℂ | 1 / ((m:ℝ)+1) ≤ dist (IGBlueprint.pt z) (ST2.standardMarks i)} :=
    isClosed_le continuous_const (OnePoint.continuous_coe.dist continuous_const)
  exact closure_minimal (fun z hz => (hz i).le) hc hz

theorem chartWindow_compact (m : ℕ) : IsCompact (closure (chartWindow m : Set ℂ)) := by
  have hm : (0:ℝ) < 1 / ((m:ℝ)+1) := by positivity
  have hK : IsCompact {w : ST1.Sphere | 1 / ((m:ℝ)+1) ≤ dist w (ST2.standardMarks 2)} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hemb : IsOpenEmbedding (IGBlueprint.pt : ℂ → ST1.Sphere) := OnePoint.isOpenEmbedding_coe
  have hsub : {w : ST1.Sphere | 1 / ((m:ℝ)+1) ≤ dist w (ST2.standardMarks 2)} ⊆
      range (IGBlueprint.pt : ℂ → ST1.Sphere) := by
    intro w hw
    induction w using OnePoint.rec with
    | infty =>
      have h0 : dist (OnePoint.infty : ST1.Sphere) (ST2.standardMarks 2) = 0 := dist_self _
      have : 1 / ((m:ℝ)+1) ≤ dist (OnePoint.infty : ST1.Sphere) (ST2.standardMarks 2) := hw
      linarith
    | coe z => exact ⟨z, rfl⟩
  have hpre := hemb.isInducing.isCompact_preimage' hK hsub
  exact hpre.of_isClosed_subset isClosed_closure fun z hz => chartWindow_closure m hz 2

/-- The windows are ordinary charts, in both spellings. -/
theorem chartWindow_ordinary (m : ℕ) (z : chartWindow m) : OrdinaryChart ⟨chartWindow m, z⟩ := by
  refine ⟨chartWindow_compact m, ?_⟩
  rintro i ⟨w, hw, he⟩
  have h := chartWindow_closure m hw i
  rw [he, dist_self] at h
  have : (0:ℝ) < 1 / ((m:ℝ)+1) := by positivity
  linarith

theorem chartWindow_away (m : ℕ) : ST2.ChartAway (Homeomorph.refl ST2.Sphere) (chartWindow m) := by
  refine ⟨chartWindow_compact m, ?_⟩
  rintro _ ⟨w, hw, rfl⟩ ⟨i, hi⟩
  have h := chartWindow_closure m hw i
  have hi' : ST2.standardMarks i = IGBlueprint.pt w := hi
  rw [hi', dist_self] at h
  have : (0:ℝ) < 1 / ((m:ℝ)+1) := by positivity
  linarith

/-- Compact parts of the sphere away from the marks lie in one window. -/
theorem mem_chartWindow {ρ : ℝ} {m : ℕ} (hm : 1 / ((m:ℝ)+1) < ρ) {w : ST1.Sphere}
    (h : ∀ i, ρ ≤ dist w (ST2.standardMarks i)) : ∃ z : chartWindow m, IGBlueprint.pt (z : ℂ) = w := by
  induction w using OnePoint.rec with
  | infty =>
    have h0 : dist (OnePoint.infty : ST1.Sphere) (ST2.standardMarks 2) = 0 := dist_self _
    have h1 := h 2
    have : (0:ℝ) < 1 / ((m:ℝ)+1) := by positivity
    linarith
  | coe z => exact ⟨⟨z, fun i => hm.trans_le (h i)⟩, rfl⟩

end CriticalFK.P526
