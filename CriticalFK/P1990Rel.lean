import CriticalFK.P1990Fresh

/-! P1990, part 7: **the words for the open pieces.** Everything is said about `Stand` = (fields of the input, base of the exploration); sources, targets and root point do not occur any more.
* `Paired`: one signed field and one central wall, seen through w ↦ z + a w (the first two clauses of `P1998.MovedEnds`);
* `Mates`: the caller k' of e' is the caller k of e (`P1998.Partner`);
* `TwinRim`: the lengths on the rims of two mates, as measures on the sphere;
* `OverPairs`: a statement on couplings of the bases of two surfaces. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1990
open I01 P701 P1622 P598 P1998 K13

/-- An exploration with this base and idle ends: for readings which do not look at the ends. -/
def bare (e : Base) : Data := (withBase e,pt 0)

/-- One signed field and one central wall, through the similarity. -/
structure Paired (z a : ℂ) (e e' : Base) : Prop where
  field : e'.1 = (zoomFields z a 0 (e.2.1,e.1)).2
  root : if z = 0 ∧ a = 1 then e'.2.2.1 = e.2.2.1 else
    S11.wallTrace (S11.comparisonWalls e'.1) e'.2.2.1 = affineSphere z a ⁻¹' S11.wallTrace (S11.comparisonWalls e.1) e.2.2.1

def Mates (z a : ℂ) (e e' : Base) (k k' : ℕ) : Prop := Met (withBase e) k ∧ Partner z a (bare e) (bare e') k k'

/-- The length on the rim of caller k, as a measure on the sphere. -/
def lengthOn (e : Base) (k : ℕ) : Measure Sph := (rim (withBase e) k).map (quantum (withBase e) k).embed

/-- The blue root. -/
def rootOf (e : Base) : ℕ := rootCaller (withBase e) true

/-- Lengths `m` (surface x) and `m'` (surface y) on one rim. Off the balls they have the same null sets; on U the length of y is that of x divided by t; both see every arc. -/
structure TwinRim (t : ℝ) (z a : ℂ) (U : Window) (S : Finset ℂ) (ρ : ℝ) (m m' : Measure Sph) : Prop where
  pos : m ≠ 0
  pos' : m' ≠ 0
  atoms : ∀ p, m {p} = 0
  arcs : ∀ G : Set Sph, IsOpen G → m G ≠ 0 → m' (affineSphere z a ⁻¹' G) ≠ 0
  near : ∀ W : Window, (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (W : Set ℂ)) → m.restrict (onSphere (seen z a W)) ≪ m'.map (affineSphere z a)
  same : (m'.map (affineSphere z a)).restrict (onSphere (seen z a U)) = (ENNReal.ofReal t)⁻¹ • m.restrict (onSphere (seen z a U))

/-- Φ holds for any coupling of the bases of any two surfaces, if the fields are moved and the bases are paired. -/
def OverPairs (Φ : ℝ → ℂ → ℂ → Window → Finset ℂ → ℝ → Measure (Stand × Stand) → Prop) : Prop :=
  ForPairs fun x y _ _ t => ∀ q q', IsExploration q (inputLaw x) → IsExploration q' (inputLaw y) →
    ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ (U : Window) (ρ : ℝ), 0 < ρ → (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) →
    ∀ Θ : Measure (Stand × Stand), Couples (standLaw x q) (standLaw y q') Θ → (∀ᵐ u ∂Θ, MovedFields t z a U S ρ (u.1.1,u.2.1)) → (∀ᵐ u ∂Θ, Paired z a u.1.2 u.2.2) →
      Φ t z a U S ρ Θ

/-- **Lengths on the rims of mates** (and of the two blue roots); a caller inside O, O well inside U, has its rim in U. -/
def TwinRims : Prop := OverPairs fun t z a U S ρ Θ => ∀ᵐ u : Stand × Stand ∂Θ,
  TwinRim t z a U S ρ (lengthOn u.1.2 (rootOf u.1.2)) (lengthOn u.2.2 (rootOf u.2.2)) ∧
  ∀ k k', Mates z a u.1.2 u.2.2 k k' → TwinRim t z a U S ρ (lengthOn u.1.2 k) (lengthOn u.2.2 k') ∧
    ∀ O : Window, Inside O U → S11.InternalCaller (P598.caller (withBase u.1.2) k) (points (seen z a O)) →
      lengthOn u.1.2 k (onSphere (seen z a U))ᶜ = 0 ∧ lengthOn u.2.2 k' (affineSphere z a ⁻¹' onSphere (seen z a U))ᶜ = 0

/-- **Measurability**: being mates, and lying inside O. -/
def MatesMeasurable : Prop := OverPairs fun _ z a _ _ _ Θ =>
  (∀ k k', NullMeasurableSet {u : Stand × Stand | Mates z a u.1.2 u.2.2 k k'} Θ) ∧
  ∀ (O : Window) (k : ℕ), IsCompact (closure (points O)) → NullMeasurableSet {u : Stand × Stand | Met (withBase u.1.2) k ∧ S11.InternalCaller (P598.caller (withBase u.1.2) k) (points O)} Θ

/-- **Few callers cross**: only finitely many callers which do not lie in O have rim in V. -/
def FewCross : Prop := ForPairs fun x _ _ _ _ => ∀ q, IsExploration q (inputLaw x) → ∀ V O : Window, Inside V O → ∀ᵐ e : Stand ∂standLaw x q,
  {k | Met (withBase e.2) k ∧ ¬S11.InternalCaller (P598.caller (withBase e.2) k) (points O) ∧ lengthOn e.2 k (onSphere V) ≠ 0}.Finite

/-- Added field; signed field and number of the central wall. -/
abbrev Marks := S10.AuxiliaryField × (S10.AuxiliaryField × ℕ)
def marks (e : Stand) : Marks := (e.1.2,(e.2.1,e.2.2.2.1))
theorem marks_measurable : Measurable marks := by unfold marks; fun_prop

/-- **Signs and central wall do not see the real field**: up to null sets the real field and (J,J',central wall) are independent. -/
def SignsApart : Prop := ForPairs fun x _ _ _ _ => ∀ q, IsExploration q (inputLaw x) →
  (standLaw x q).map (fun e => (e.1.1,marks e)) ≪ ((standLaw x q).map fun e => e.1.1).prod ((standLaw x q).map marks) ∧
  ((standLaw x q).map fun e => e.1.1).prod ((standLaw x q).map marks) ≪ (standLaw x q).map fun e => (e.1.1,marks e)

/-- J, J' and the central wall, moved by the similarity. -/
def MovedMarks (z a : ℂ) (m m' : Marks) : Prop :=
  m'.1 = S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ m.1) ∧
  m'.2.1 = S10.scalarPullback ⊤ ⊤ (fun w => z + a * w) (S10.localField ⊤ m.2.1) ∧
  if z = 0 ∧ a = 1 then m'.2.2 = m.2.2 else
    S11.wallTrace (S11.comparisonWalls m'.2.1) m'.2.2 = affineSphere z a ⁻¹' S11.wallTrace (S11.comparisonWalls m.2.1) m.2.2

/-- **One class of (J,J',central wall) for all surfaces, and it is kept by similarities.** -/
def SignsMove : Prop := ForPairs fun x y _ _ _ => ∀ q q', IsExploration q (inputLaw x) → IsExploration q' (inputLaw y) → ∀ z a : ℂ, a ≠ 0 →
  ∃ ζ : Marks → Marks, Measurable ζ ∧ (∀ᵐ m ∂(standLaw x q).map marks, MovedMarks z a m (ζ m)) ∧ ((standLaw x q).map marks).map ζ ≪ (standLaw y q').map marks

end CriticalFK.P1990
