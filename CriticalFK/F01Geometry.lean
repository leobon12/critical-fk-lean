import QLE.StatementCDefs
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Constructions
import Mathlib.Logic.Relation

/-!
# F01: oriented equilateral triangle quotients

All triangles have the same counterclockwise coordinates. Side pairings reverse
the boundary parameter, so they preserve the surface orientation. No embedding
or conformal uniformization is part of the data. The hypothesis that the
quotient is a sphere is stated separately in `F01Statement`.
-/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole)

namespace CriticalFK.F01

/-- Barycentric coordinates `(u,v)` for the closed triangle with vertices
`0`, `1`, and `1/2 + i sqrt(3)/2`. -/
def triangleSet : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

abbrev Triangle := triangleSet

def omega : ℂ := (1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I

def triangleCoord (p : Triangle) : ℂ := (p.val.1 : ℂ) + (p.val.2 : ℂ) * omega

def corner : Fin 3 → Triangle
  | 0 => ⟨(0, 0), by norm_num [triangleSet]⟩
  | 1 => ⟨(1, 0), by norm_num [triangleSet]⟩
  | 2 => ⟨(0, 1), by norm_num [triangleSet]⟩

abbrev Interval := Set.Icc (0 : ℝ) 1

def reverseParam (t : Interval) : Interval :=
  ⟨1 - t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩

/-- Counterclockwise parameterization of the three whole sides. -/
def edge : Fin 3 → Interval → Triangle
  | 0, t => ⟨(t.val, 0), by
      exact ⟨t.property.1, le_rfl, by simpa using t.property.2⟩⟩
  | 1, t => ⟨(1 - t.val, t.val), by
      exact ⟨by linarith [t.property.2], t.property.1, by simp⟩⟩
  | 2, t => ⟨(0, 1 - t.val), by
      exact ⟨le_rfl, by linarith [t.property.2], by linarith [t.property.1]⟩⟩

/-- A fixed-point-free involution on side occurrences. Faces, edges, and vertices
may be identified with other occurrences of themselves. -/
structure SidePairing (n : ℕ) where
  pair : Fin n × Fin 3 → Fin n × Fin 3
  involutive : Function.Involutive pair
  no_fixed : ∀ s, pair s ≠ s

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

/-- One elementary whole-side identification, with reversed orientation. -/
def Rel (x y : Fin n × Triangle) : Prop :=
  ∃ s : Fin n × Fin 3, ∃ t : Interval,
    x = (s.1, edge s.2 t) ∧
    y = ((P.pair s).1, edge (P.pair s).2 (reverseParam t))

def setoid : Setoid (Fin n × Triangle) := Relation.EqvGen.setoid P.Rel

/-- The actual quotient, equipped with the quotient topology. -/
abbrev Space := Quotient P.setoid

def face (i : Fin n) (p : Triangle) : P.Space := Quotient.mk P.setoid (i, p)

def vertices : Set P.Space := Set.range fun s : Fin n × Fin 3 => P.face s.1 (corner s.2)

/-- An oriented flat chart: in each incident triangle it is locally a complex
rotation followed by a translation. The locality is in the *closed* triangle,
so this includes charts crossing side interiors. Vertices are excluded.

This is a predicate on actual open partial homeomorphisms, not an assumed atlas.
The rotation condition specifies the orientation of the quotient surface. -/
def IsFlatChart (e : OpenPartialHomeomorph P.Space ℂ) : Prop :=
  (∀ x ∈ e.source, x ∉ P.vertices) ∧
  ∀ (i : Fin n) (p : Triangle), P.face i p ∈ e.source →
    ∃ a b : ℂ, ‖a‖ = 1 ∧
      ∀ᶠ q in 𝓝 p, P.face i q ∈ e.source ∧
        e (P.face i q) = a * triangleCoord q + b

/-- A homeomorphism to the Riemann sphere, holomorphic in every oriented flat
chart, using the reciprocal target coordinate when its value is infinity.
For a homeomorphism, holomorphicity in oriented charts implies preservation
of orientation. No choice of cone charts or global conformal map is assumed. -/
def IsUniformization (f : P.Space ≃ₜ Sph) : Prop :=
  ∀ e : OpenPartialHomeomorph P.Space ℂ, P.IsFlatChart e →
    ∀ z ∈ e.target, DifferentiableAt ℂ
      (fun w => QLE.StatementC.coordNear (f (e.symm z)) (f (e.symm w))) z

end SidePairing
end CriticalFK.F01
