import MoT.Pf.S23_I1ra
import LQGMetric.Field.CircleAvgCont

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P11

/-- Circle-average approximating measures, at arbitrary positive radii. -/
def circleMeasure (γ : ℝ) (g : PlaneField) (ε : ℝ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal
    (ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg g ε z)))

/-- The actual circle averages are locally continuous and their area measures
converge through all positive real radii in this window. -/
def CircleWindow (γ : ℝ) (V : Window) (g : PlaneField) : Prop :=
  (∀ K : Set ℂ, IsCompact K → K ⊆ points V →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (LQGMetric.circleAvg g ε) K) ∧
  vagueLocal (points V) (circleMeasure γ g)
    (qArea γ (restrictField V g))

/-- A single event for all continuous additions and all conformal charts.
The plane extension is quantified so the assertion reads only the window. -/
def CircleRule (γ : ℝ) (U : Window) (h : Fld U) : Prop :=
  ∀ u : ℂ → ℝ, ContinuousOn u (points U) → ∀ (V : Window) (ψ : ℂ → ℂ),
    Conf ψ V U → ∀ g : PlaneField,
      restrictField V g = chg γ V ψ (h + regular U u) → CircleWindow γ V g

theorem circleRule_add {γ : ℝ} {U : Window} {h : Fld U} (hh : CircleRule γ U h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    CircleRule γ U (h + regular U u) := by
  intro v hv V ψ hψ g hg
  apply hh (fun z => u z + v z) (hu.add hv) V ψ hψ g
  rw [S03S2.reg_add (S03S2.loc_cont hu) (S03S2.loc_cont hv), ← add_assoc]
  exact hg

theorem circleRule_plane_chart {γ : ℝ} {h : PlaneField} (hh : CircleRule γ ⊤ h)
    {τ σ : ℂ → ℂ} (hτ : Conf τ ⊤ ⊤) (hσ : Continuous σ)
    (hστ : ∀ z, σ (τ z) = z) (_hτσ : ∀ z, τ (σ z) = z) :
    CircleRule γ ⊤ (chg γ ⊤ τ h) := by
  intro u hu V ψ hψ g hg
  have hu' : Continuous u := continuousOn_univ.1 hu
  have he : chg γ ⊤ τ h + regular ⊤ u =
      chg γ ⊤ τ (h + regular ⊤ (fun z => u (σ z))) := by
    change chg γ ⊤ τ h + regular ⊤ u = chg γ ⊤ τ (h + regular ⊤ (u ∘ σ))
    rw [S03S2.chg_add γ hτ h (hu'.comp hσ).continuousOn]
    congr 1
    congr 1
    funext z
    simp only [Function.comp_apply, hστ]
  rw [he, chg_comp γ hτ hψ] at hg
  exact hh (fun z => u (σ z)) (hu'.comp hσ).continuousOn V (τ ∘ ψ)
    (hτ.comp hψ) g hg

theorem circleRule_self {γ : ℝ} {h : PlaneField} (hh : CircleRule γ ⊤ h) :
    CircleWindow γ ⊤ h := by
  apply hh (fun _ => 0) continuousOn_const ⊤ id (S03S2.conf_incl le_rfl) h
  rw [regular_zero, add_zero, chg_id]
  ext φ
  rw [Lib.N21_2Fin.restrict_eval (show (⊤ : Window) ≤ ⊤ from le_rfl) h φ φ rfl]

end CriticalFK.P11
