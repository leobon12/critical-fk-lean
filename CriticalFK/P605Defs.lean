import CriticalFK.S49Statements1

/-! Finite-height and separated-collar interfaces for the disk-to-sphere limit. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P605
open S49

abbrev Rad := S01.VectorPath × S01.VectorPath
def radLaw : Measure Rad := S01.vectorWiener.prod S01.vectorWiener
abbrev Collar := Fld (ringWin (Real.exp (-1)))
def collar (G : PField) : Collar := restrictField _ G
def collarLaw : Measure Collar := halfLat.map collar
def latCore (K : ℝ) : Measure (Fld (coreWin K)) :=
  S01.lateralLaw.map (restrictField (coreWin K))
def inner (K R : ℝ) (G : PField) : Fld (coreWin K) :=
  chg 0 (coreWin K) (fun z => (Real.exp (-R) : ℂ) * z) G
def joint (K R : ℝ) : Measure (Collar × Fld (coreWin K)) :=
  halfLat.map (fun G => (collar G, inner K R G))
def independent (K : ℝ) : Measure (Collar × Fld (coreWin K)) :=
  collarLaw.prod (latCore K)
def zoom (K s : ℝ) (G : Fld (coreWin K)) : Fld (coreWin K) :=
  chg 0 (coreWin K) (fun z => (Real.exp (-s) : ℂ) * z) G
def paint (K : ℝ) (w : Rad) (h : ℝ) (G : Fld (coreWin K)) :
    ℝ × Fld (coreWin K) :=
  (h, G + regular (coreWin K) (fun z =>
    h - deficit w (Real.log ‖z‖) - 2 * Real.log ‖z‖))
def radHeight (m : ℝ) : Measure (Rad × ℝ) :=
  radLaw.prod (volume.restrict (Icc (-m) m))
def edge (b : Collar → ℝ) (l : ℝ) (c : Collar) : ℝ := Real.log l - b c
def good (b : Collar → ℝ) (l R : ℝ) (a : Rad × ℝ) (c : Collar) : Prop :=
  edge b l c < a.2 ∧ R < lastTime a.1 (a.2 - edge b l c)
def cutTest (K l R : ℝ) (b : Collar → ℝ)
    (F : ℝ × Fld (coreWin K) → ℝ≥0∞) (a : Rad × ℝ)
    (q : Collar × Fld (coreWin K)) : ℝ≥0∞ :=
  if good b l R a q.1 then
    F (paint K a.1 a.2 (zoom K (lastTime a.1 (a.2 - edge b l q.1) - R) q.2))
  else 0
def cutIntegral (K m l R : ℝ) (b : Collar → ℝ)
    (F : ℝ × Fld (coreWin K) → ℝ≥0∞)
    (μ : Measure (Collar × Fld (coreWin K))) : ℝ≥0∞ :=
  2 * ∫⁻ a, ∫⁻ q, cutTest K l R b F a q ∂μ ∂radHeight m
def badMass (m l R : ℝ) (b : Collar → ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ c, if good b l R a c then 0 else 1 ∂collarLaw ∂radHeight m

def Close (x y e : ℝ≥0∞) : Prop := x ≤ y + e ∧ y ≤ x + e
def TestClose {A : Type*} [MeasurableSpace A] (μ ν : Measure A) (e : ℝ≥0∞) : Prop :=
  ∀ F : A → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) →
    Close (∫⁻ x, F x ∂μ) (∫⁻ x, F x ∂ν) e
def BoundaryFactor (b : Collar → ℝ) : Prop :=
  Measurable b ∧ ∀ᵐ G ∂halfLat, ∀ l : ℝ, 0 < l →
    edgeValue l G = edge b l (collar G)

theorem Close.symm {x y e : ℝ≥0∞} (h : Close x y e) : Close y x e :=
  ⟨h.2, h.1⟩
theorem Close.trans {x y z e f : ℝ≥0∞} (h : Close x y e) (k : Close y z f) :
    Close x z (e + f) := by
  constructor
  · calc
      x ≤ y + e := h.1
      _ ≤ (z + f) + e := add_le_add k.1 le_rfl
      _ = z + (e + f) := by ac_rfl
  · calc
      z ≤ y + f := k.2
      _ ≤ (x + e) + f := add_le_add h.2 le_rfl
      _ = x + (e + f) := by ac_rfl
theorem Close.mono {x y e f : ℝ≥0∞} (h : Close x y e) (hef : e ≤ f) :
    Close x y f :=
  ⟨h.1.trans (add_le_add le_rfl hef), h.2.trans (add_le_add le_rfl hef)⟩

end CriticalFK.P605
