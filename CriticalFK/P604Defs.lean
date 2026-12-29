import CriticalFK.S49Statements1
import CriticalFK.S01StatementsCylinder
import CriticalFK.S04Statements4
import MoT.LevBasic

/-! P604, definitions for the proof of `S49.E1_polar`. Below 2 the disk of `E1_below` is written over the SAME sample space as the disk at 2 (`below`), by the
decomposition of the Brownian motion at its maximum `M` (`Gap1`). Then `γ → 2`. The convergence of the AREA of `below` is never needed: on `M ≤ m`
the area is tight, for `M > m` it is large (`Tails`); the constant 2 comes from the area law at 2 for large areas (`Gap8`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P604
open S49

abbrev Two := S01.VectorPath × S01.VectorPath
def twoLaw : Measure Two := S01.vectorWiener.prod S01.vectorWiener
instance : IsProbabilityMeasure twoLaw := by unfold twoLaw; infer_instance

/-- The deficit with drift `a`, two-sided. -/
def dfc (a : ℝ) (w : Two) (t : ℝ) : ℝ := S01.radialDeficit a (w.1, w.2, 0) t
/-- Last time on the outer side at which the deficit is at most `M`. -/
def endT (a : ℝ) (w : Two) (M : ℝ) : ℝ := sSup {t | 0 ≤ t ∧ dfc a w t ≤ M}
/-- `Q - γ`. -/
def dr (γ : ℝ) : ℝ := Q γ - γ

/-- The disk of perimeter `l`, below 2 and at 2, on one sample space. -/
def below (γ l : ℝ) (p : PolarSample) : PField :=
  p.2.1 + regular pWin fun u => 2 / γ * Real.log (l / (perim γ p.2.1).toReal) + p.2.2 -
    dfc (dr γ) p.1 (Real.log ‖u‖ + endT (dr γ) p.1 p.2.2) - Q γ * Real.log ‖u‖

/-- The weight of `E1_below`; it is 1 at 2. -/
def wgt (γ : ℝ) (G : PField) : ℝ := (perim γ G).toReal ^ (2 / γ * dr γ)

/-- The motion with the maximum `M`, from the two deficits. -/
def maxPath (a : ℝ) (q : Two × ℝ) : MoT.HalfPath :=
  MoT.Lev.toC fun t => a * t + q.2 - dfc a q.1 (endT a q.1 q.2 - t)

/-- The lateral field with the charge which makes its area stationary in `log|u|`. -/
def charged (γ : ℝ) (G : PField) : PField := G + regular pWin fun u => -(Q γ * Real.log ‖u‖)
def band (s : ℝ) : Set ℂ := {u | u ≠ 0 ∧ ‖u‖ < 1 ∧ s ≤ -Real.log ‖u‖ ∧ -Real.log ‖u‖ ≤ s + 1}

/-! ## The facts which the pieces give -/

def Perimeter : Prop :=
  (∀ γ, S04.Subcritical γ ∨ γ = 2 → AEMeasurable (fun G : PField => perim γ G) halfLat ∧ ∀ᵐ G ∂halfLat, 0 < perim γ G ∧ perim γ G < ⊤) ∧
  TendstoInMeasure halfLat (fun γ G => (perim γ G).toReal) (𝓝[<] (2 : ℝ)) (fun G => (perim 2 G).toReal) ∧
  ∃ q > (0 : ℝ), ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∫⁻ G, perim γ G ^ q ∂halfLat ≤ C

def AreaUp : Prop := ∃ q > (0 : ℝ), q ≤ 1 ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ k : ℕ,
  ∫⁻ G, S01.normalizedChaos γ (charged γ G) (band k) ^ q ∂halfLat ≤ C

def AreaLow : Prop := ∃ q > (0 : ℝ), ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ s : ℝ, 1 ≤ s →
  ∫⁻ G, S01.normalizedChaos γ (charged γ G) (band s) ^ (-q) ∂halfLat ≤ C

/-- For a fixed height `M`: the two deficits and the lateral field with its weight. -/
def sect (γ : ℝ) : Measure (Two × PField) := twoLaw.prod (halfLat.withDensity fun G => ENNReal.ofReal (wgt γ G))

/-- The area is `e^{γM}` up to a tight factor, with a power bound from below, uniformly in the height `M`; the weight tends to 1. -/
def Tails : Prop :=
  Tendsto (fun γ => ∫⁻ G, ENNReal.ofReal |wgt γ G - 1| ∂halfLat) (𝓝[<] (2 : ℝ)) (𝓝 0) ∧
  ∀ l : ℝ, 0 < l →
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ M : ℝ, 0 < M →
      sect γ {x | ENNReal.ofReal (A * Real.exp (γ * M)) < mass γ (below γ l (x.1, x.2, M))} ≤ ε) ∧
    ∃ q C : ℝ, 0 < q ∧ 0 < C ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ M V : ℝ, 0 < M → 0 < V →
      sect γ {x | mass γ (below γ l (x.1, x.2, M)) ≤ ENNReal.ofReal V} ≤ ENNReal.ofReal (C * V ^ q * Real.exp (-(q * γ * M)))

def FieldLimit : Prop := ∀ l : ℝ, 0 < l →
  (∀ γ, S04.Subcritical γ ∨ γ = 2 → AEMeasurable (below γ l) polarLaw) ∧
  ∀ φ : Test pWin, ∀ᵐ M ∂volume.restrict (Ioi (0 : ℝ)),
    TendstoInMeasure (twoLaw.prod halfLat) (fun γ x => below γ l (x.1, x.2, M) φ) (𝓝[<] (2 : ℝ)) fun x => below 2 l (x.1, x.2, M) φ

/-- Convergence of `Λ γ` on functions of finitely many values of the field and of the area, the area in a compact part of `(0, ∞)`. -/
def CylLimit (Λ : ℝ → Measure PField) : Prop :=
  ∀ (n : ℕ) (φ : Fin n → Test pWin) (f : (Fin n → ℝ) → ℝ) (g : ℝ → ℝ), Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
    Continuous g → (∀ v, g v ∈ Icc (0 : ℝ) 1) → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
    Tendsto (fun γ => ∫⁻ h, ENNReal.ofReal (f (fun i => h (φ i)) * g (mass γ h).toReal) ∂Λ γ) (𝓝[<] (2 : ℝ))
      (𝓝 (∫⁻ h, ENNReal.ofReal (f (fun i => h (φ i)) * g (mass 2 h).toReal) ∂Λ 2))

/-- The area at 2. -/
def AreaLaw (l : ℝ) (Λ : Measure PField) : Prop :=
  AEMeasurable (fun h : PField => (mass 2 h).toReal) Λ ∧ (∀ᵐ h ∂Λ, 0 < mass 2 h ∧ mass 2 h < ⊤) ∧
  Λ.map (fun h => (mass 2 h).toReal) = volume.withDensity fun v => ENNReal.ofReal v * S04.areaDensity 1 l v

/-- The law below 2 on the common sample space, up to a constant. -/
def belowLaw (γ l : ℝ) : Measure PField :=
  (polarLaw.withDensity fun p => ENNReal.ofReal (Real.exp (-(2 * dr γ * p.2.2))) * ENNReal.ofReal (wgt γ p.2.1)).map (below γ l)

end CriticalFK.P604
