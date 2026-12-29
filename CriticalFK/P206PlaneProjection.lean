import CriticalFK.P200Field
import IGBlueprint.Lib.N25_1PlaneMarkov
import IGBlueprint.Lib.N21_2FieldSequence

/-! The deterministic Markov projection of the actual auxiliary field.
The quotient remainder, rather than a newly chosen real phase, is retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 LQGMetric InteractingSLE.GFF Lib

theorem auxiliary_rep_law : HasLawOn auxiliaryLaw
    (fun J : AuxiliaryField => J.rep) ((Gauge.turns commonPeriod).planeLaw ⊤) := by
  refine ⟨(N21_2Fin.measurable_rep commonPeriod_pos).aemeasurable, ?_⟩
  unfold Gauge.planeLaw Gauge.localize Gauge.pin auxiliaryLaw
  congr 1
  funext J
  rw [N21_2.restrictField_self]
  change J.rep = (reduceField commonPeriod J.rep).rep
  rw [N21_2Fin.reduce_rep commonPeriod_pos]

/-- An absolute Dirichlet projection independent of the remaining quotient
field, with a harmonic real remainder and zero exterior restriction. -/
theorem auxiliary_markov_projection (V : Window) (hV : ZBAdmissible V) :
    ∃ G : PlaneField → PlaneField, Measurable G ∧
      (∀ T c, G (shift T c) = G T) ∧
      IsZBGFFExtOn V ⊤ (fun J : AuxiliaryField => G J.rep) auxiliaryLaw ∧
      IndepFun (fun J : AuxiliaryField => G J.rep)
        (fun J => reduceField commonPeriod (J.rep - G J.rep)) auxiliaryLaw ∧
      (∀ᵐ J ∂auxiliaryLaw,
        restrictDist (outsideOpens V ⊤) (G J.rep) = 0) ∧
      ∀ᵐ J ∂auxiliaryLaw, HarmonicDist (J.rep - G J.rep) (points V) := by
  obtain ⟨G, hG, hshift, hspec⟩ := N25_1.exists_plane_markovMap V hV
  have hh := auxiliary_rep_law
  obtain ⟨hzero, hout, hind, hharm⟩ := hspec commonPeriod_pos hh
  let H : AuxiliaryField → PlaneField := hh.1.mk (fun J => J.rep)
  have hH : Measurable H := hh.1.measurable_mk
  have he : (fun J : AuxiliaryField => J.rep) =ᵐ[auxiliaryLaw] H := hh.1.ae_eq_mk
  have hrep : Measurable (fun J : AuxiliaryField => J.rep) :=
    N21_2Fin.measurable_rep commonPeriod_pos
  have hgm : Measurable (fun J : AuxiliaryField => G J.rep) := hG.comp hrep
  have hge : (fun J : AuxiliaryField => G (H J)) =ᵐ[auxiliaryLaw] fun J => G J.rep :=
    he.symm.mono fun _ hx => congrArg G hx
  have hz : IsZBGFFExtOn V ⊤ (fun J : AuxiliaryField => G J.rep) auxiliaryLaw := by
    exact hzero.of_map_eq (hG.comp hH) hgm (Measure.map_congr hge) measurable_id
  have hi : IndepFun (fun J : AuxiliaryField => G J.rep)
      (fun J => (Gauge.turns commonPeriod).pin (J.rep - G J.rep)) auxiliaryLaw := by
    apply hind.congr hge
    filter_upwards [he] with J hJ
    rw [hJ]
  have hir := hi.comp measurable_id (N21_2Fin.measurable_reduce commonPeriod)
  have hepin : (fun J : AuxiliaryField => reduceField commonPeriod
      ((Gauge.turns commonPeriod).pin (J.rep - G J.rep))) =
      (fun J => reduceField commonPeriod (J.rep - G J.rep)) := by
    funext J
    exact N21_2Fin.reduce_rep commonPeriod_pos _
  change IndepFun (fun J : AuxiliaryField => G J.rep)
    (fun J => reduceField commonPeriod
      ((Gauge.turns commonPeriod).pin (J.rep - G J.rep))) auxiliaryLaw at hir
  rw [hepin] at hir
  refine ⟨G, hG, hshift, hz, hir, ?_, ?_⟩
  · filter_upwards [hout, he] with J hJ heJ
    change restrictDist (outsideOpens V ⊤) (G (H J)) = 0 at hJ
    rwa [← heJ] at hJ
  · filter_upwards [hharm, he] with J hJ heJ
    change HarmonicDist (H J - G (H J)) (points V) at hJ
    rwa [← heJ] at hJ

/-- A single interior projection, chosen before observation windows. -/
structure AuxiliaryProjection (U : Window) where
  map : PlaneField → PlaneField
  measurable : Measurable map
  shift : ∀ T c, map (IGBlueprint.shift T c) = map T
  noise : IsZBGFFExtOn U ⊤ (fun J : AuxiliaryField => map J.rep) auxiliaryLaw
  independent : IndepFun (fun J : AuxiliaryField => map J.rep)
    (fun J => reduceField commonPeriod (J.rep - map J.rep)) auxiliaryLaw
  zero : ∀ᵐ J ∂auxiliaryLaw, restrictDist (outsideOpens U ⊤) (map J.rep) = 0
  harmonic : ∀ᵐ J ∂auxiliaryLaw, HarmonicDist (J.rep - map J.rep) (points U)

theorem exists_auxiliaryProjection (U : Window) (hU : ZBAdmissible U) :
    Nonempty (AuxiliaryProjection U) := by
  obtain ⟨G, hG, hs, hn, hi, hz, hh⟩ := auxiliary_markov_projection U hU
  exact ⟨⟨G, hG, hs, hn, hi, hz, hh⟩⟩

theorem localField_reduce (V : Window) (T : PlaneField) :
    localField V (reduceField commonPeriod T) = reduceField commonPeriod (restrictField V T) := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (reduceField commonPeriod T).rep = shift T (j * commonPeriod) := by
    refine ⟨-⌊T (unitTest ⊤) / commonPeriod⌋, ?_⟩
    rw [N21_2.rep_reduce commonPeriod_pos, N21_2.canon]
  change reduceField commonPeriod (restrictField V (reduceField commonPeriod T).rep) = _
  rw [hj, N25_2.restrictField_shift]
  exact (N21_2Fin.reduce_eq_iff.mpr ⟨j, rfl⟩).symm

/-- Removing a distribution which is zero in the observed collar leaves
the exact local quotient field unchanged. -/
theorem localField_remove_zero (V : Window) (J : AuxiliaryField) (N : PlaneField)
    (hN : restrictField V N = 0) :
    localField V (reduceField commonPeriod (J.rep - N)) = localField V J := by
  rw [localField_reduce]
  change reduceField commonPeriod (restrictField V (J.rep - N)) =
    reduceField commonPeriod (restrictField V J.rep)
  congr 1
  apply N25_2Pin.fld_ext
  intro φ
  have he := congrArg (fun T : Fld V => T φ) hN
  simp only [N2_3R.restrictField_apply le_top] at he ⊢
  change J.rep (asTest ⊤ φ) - N (asTest ⊤ φ) = J.rep (asTest ⊤ φ)
  rw [show N (asTest ⊤ φ) = 0 from he, sub_zero]

end CriticalFK.P206
