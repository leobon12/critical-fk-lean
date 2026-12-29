import CriticalFK.F01Coordinates
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Actual flat charts covering the interiors of all faces. -/

noncomputable section
open Set Filter Topology

namespace CriticalFK.F01

abbrev TriangleInterior := {p : Triangle // IsInterior p}

instance : Nonempty TriangleInterior :=
  ⟨⟨⟨(1 / 3, 1 / 3), by norm_num [triangleSet]⟩, by norm_num [IsInterior]⟩⟩

def strictTriangleSet : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

theorem isOpen_strictTriangleSet : IsOpen strictTriangleSet :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

def interiorPlane : TriangleInterior ≃ₜ strictTriangleSet where
  toFun p := ⟨p.val.val, p.property⟩
  invFun p := ⟨⟨p.val, p.property.1.le, p.property.2.1.le, p.property.2.2.le⟩, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def interiorCoord (p : TriangleInterior) : ℂ := triangleCoord p.val

theorem interiorCoord_openEmbedding : IsOpenEmbedding interiorCoord :=
  planeCoord.isOpenEmbedding.comp
    (isOpen_strictTriangleSet.isOpenEmbedding_subtypeVal.comp interiorPlane.isOpenEmbedding)

def interiorCoordChart : OpenPartialHomeomorph TriangleInterior ℂ :=
  interiorCoord_openEmbedding.toOpenPartialHomeomorph interiorCoord

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem face_image_open {U : Set Triangle} (hU : IsOpen U)
    (hi : ∀ p ∈ U, IsInterior p) (i : Fin n) : IsOpen (P.face i '' U) := by
  have hpre : (@Quotient.mk' _ P.setoid) ⁻¹' (P.face i '' U) = {i} ×ˢ U := by
    ext x
    constructor
    · rintro ⟨p, hp, he⟩
      have he' : P.face i p = P.face x.1 x.2 := he
      obtain ⟨h₁, h₂⟩ := (P.face_eq_iff_of_interior (hi p hp)).mp he'
      exact ⟨h₁.symm, h₂ ▸ hp⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨x.2, h₂, by change P.face i x.2 = P.face x.1 x.2; rw [← h₁]⟩
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  rw [hpre]
  exact (isOpen_discrete _).prod hU

def interiorFace (i : Fin n) (p : TriangleInterior) : P.Space := P.face i p.val

theorem interiorFace_openEmbedding (i : Fin n) : IsOpenEmbedding (P.interiorFace i) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (P.face_continuous i).comp continuous_subtype_val
  · intro p q h
    exact Subtype.ext ((P.face_eq_iff_of_interior p.property).mp h).2
  · intro U hU
    have hV : IsOpen (Subtype.val '' U : Set Triangle) :=
      isOpen_interior.isOpenMap_subtype_val U hU
    have hi : ∀ p ∈ (Subtype.val '' U : Set Triangle), IsInterior p := by
      rintro p ⟨q, _, rfl⟩
      exact q.property
    convert P.face_image_open hV hi i using 1
    exact (image_image (P.face i) (Subtype.val : TriangleInterior → Triangle) U).symm

def interiorFaceChart (i : Fin n) : OpenPartialHomeomorph TriangleInterior P.Space :=
  (P.interiorFace_openEmbedding i).toOpenPartialHomeomorph (P.interiorFace i)

def interiorChart (i : Fin n) : OpenPartialHomeomorph P.Space ℂ :=
  (P.interiorFaceChart i).symm.trans interiorCoordChart

theorem interiorChart_source (i : Fin n) :
    (P.interiorChart i).source = range (P.interiorFace i) := by
  simp [interiorChart, interiorFaceChart, interiorCoordChart,
    OpenPartialHomeomorph.trans_source]

theorem interiorChart_target (i : Fin n) :
    (P.interiorChart i).target = range interiorCoord := by
  simp [interiorChart, interiorFaceChart, interiorCoordChart,
    OpenPartialHomeomorph.trans_target]

theorem face_mem_interiorChart (i : Fin n) {p : Triangle} (hp : IsInterior p) :
    P.face i p ∈ (P.interiorChart i).source := by
  rw [P.interiorChart_source]
  exact ⟨⟨p, hp⟩, rfl⟩

theorem interiorChart_apply (i : Fin n) {p : Triangle} (hp : IsInterior p) :
    P.interiorChart i (P.face i p) = triangleCoord p := by
  change interiorCoord ((P.interiorFaceChart i).symm (P.interiorFace i ⟨p, hp⟩)) = _
  unfold interiorFaceChart
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

theorem interiorChart_flat (i : Fin n) : P.IsFlatChart (P.interiorChart i) := by
  constructor
  · intro x hx
    rw [P.interiorChart_source] at hx
    obtain ⟨p, rfl⟩ := hx
    exact (P.face_mem_vertices_iff _ _).not.mpr (interior_not_corner p.property)
  · intro j p hp
    rw [P.interiorChart_source] at hp
    obtain ⟨q, hq⟩ := hp
    obtain ⟨hij, hqp⟩ := (P.face_eq_iff_of_interior q.property).mp hq
    subst j
    have hpi : IsInterior p := hqp ▸ q.property
    refine ⟨1, 0, norm_one, ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hpi] with r hr
    exact ⟨P.face_mem_interiorChart i hr, by simpa using P.interiorChart_apply i hr⟩

end SidePairing
end CriticalFK.F01
