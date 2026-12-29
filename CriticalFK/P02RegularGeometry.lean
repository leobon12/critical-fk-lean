import CriticalFK.P02CompactGeodesics
import CriticalFK.P02Length
import PositiveQMetric.Metric.Internal
import Mathlib.Topology.Compactness.LocallyCompact

/-! Deterministic bridges from the library's metric spaces to P02's continuous
codes. They apply to disconnected windows and finite-component length metrics. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem curveLength_code_eq {U : Window} {X : Type*} [PseudoEMetricSpace X]
    (d : Distance U) (f : U → X) (he : ∀ x y, d (x, y) = edist (f x) (f y))
    (p : C(unitInterval, U)) :
    curveLength d p = LQGMetric.MetricGeometry.curveLength (f ∘ extendCurve p) 0 1 := by
  rw [curveLength_eq_curveLengthWith, ← HigherDimLQGMetric.curveLengthWith_edist]
  unfold HigherDimLQGMetric.curveLengthWith
  simp only [Function.comp_apply, he]

theorem edist_lt_top_of_preconnected {X : Type*} [PseudoEMetricSpace X]
    [PreconnectedSpace X] (x y : X) : edist x y < ∞ := by
  let S : Set X := {z | edist x z < ∞}
  have hopen : IsOpen S := isOpen_lt (continuous_const.edist continuous_id) continuous_const
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff]
    apply EMetric.isOpen_iff.mpr
    intro z hz
    refine ⟨1, one_pos, fun w hw => ?_⟩
    intro hw'
    apply hz
    exact (edist_triangle x w z).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hw', (Metric.mem_eball.mp hw).trans ENNReal.one_lt_top⟩)
  have hS : S = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, by simp [S]⟩
  have hy : y ∈ S := hS.symm ▸ mem_univ y
  exact hy

theorem internalDistance_code_eq {U : Window} {X : Type*} [EMetricSpace X]
    (d : Distance U) (e : U ≃ₜ X) (he : ∀ x y, d (x, y) = edist (e x) (e y))
    (A : Set U) (x y : U) : internalDistance d A x y =
      LQGMetric.MetricGeometry.internalEDist (e '' A) (e x) (e y) := by
  open LQGMetric.MetricGeometry in
  apply le_antisymm
  · refine le_iInf fun q => ?_
    let p : C(unitInterval, U) := ⟨e.symm ∘ q.1, e.symm.continuous.comp q.1.continuous⟩
    have h0 : p 0 = x := by simp [p]
    have h1 : p 1 = y := by simp [p]
    have hA (t : unitInterval) : p t ∈ A := by
      obtain ⟨z, hz, hez⟩ := q.2 t
      change e.symm (q.1 t) ∈ A
      rw [← hez, e.symm_apply_apply]
      exact hz
    refine (iInf_le_of_le p <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
      iInf_le_of_le hA le_rfl).trans_eq ?_
    rw [curveLength_code_eq d e he]
    congr 1
    ext t
    simp [p, extendCurve, Path.extend, Set.IccExtend]
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
    let q : Path (e x) (e y) :=
      ⟨⟨e ∘ p, e.continuous.comp p.continuous⟩, congrArg e h0, congrArg e h1⟩
    refine (internalEDist_le_pathLength (Y := e '' A) q
      (fun t => ⟨p t, hA t, rfl⟩)).trans_eq ?_
    rw [curveLength_code_eq d e he]
    rfl

/-- A continuous code of a length metric with the prescribed topology has all
the geometry required in Lemma 2.10. Local compactness supplies minimizers. -/
theorem isLocalLengthMetric_of_homeomorph {U : Window} {X : Type*} [EMetricSpace X]
    (d : Distance U) (e : U ≃ₜ X) (he : ∀ x y, d (x, y) = edist (e x) (e y))
    (hl : ∀ x y : X, LQGMetric.MetricGeometry.internalEDist univ x y = edist x y) :
    IsLocalLengthMetric d := by
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  letI : LocallyCompactSpace X := e.symm.isClosedEmbedding.locallyCompactSpace
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => by simp [he], fun x y h => ?_, fun x y => ?_, fun x y z => ?_⟩
    · exact e.injective (edist_eq_zero.mp ((he x y).symm.trans h))
    · simp only [he, edist_comm]
    · simp only [he]
      exact edist_triangle _ _ _
  · intro A
    constructor
    · intro hA x hx
      obtain ⟨r, hr, hball⟩ := EMetric.isOpen_iff.mp (e.isOpenMap A hA) (e x) ⟨x, hx, rfl⟩
      refine ⟨r, hr, fun y hy => ?_⟩
      have hym : e y ∈ e '' A := hball (by
        simpa only [Metric.mem_eball, edist_comm, ← he] using (show d (x, y) < r from hy))
      exact e.injective.mem_set_image.mp hym
    · intro hA
      have ho : IsOpen (e '' A) := EMetric.isOpen_iff.mpr (by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨r, hr, hball⟩ := hA x hx
        refine ⟨r, hr, fun y hy => ⟨e.symm y, hball ?_, e.apply_symm_apply y⟩⟩
        change d (x, e.symm y) < r
        simpa only [he, e.apply_symm_apply, edist_comm, Metric.mem_eball] using hy)
      simpa only [e.injective.preimage_image] using ho.preimage e.continuous
  · intro hU x y
    letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU
    letI : ConnectedSpace X := e.surjective.connectedSpace e.continuous
    rw [he]
    exact edist_lt_top_of_preconnected _ _
  · intro x y
    rw [internalDistance_code_eq d e he, image_univ_of_surjective e.surjective, hl, he]
  · intro x
    obtain ⟨V, hV, hx, hg⟩ := exists_local_minimizers hl (e x)
    refine ⟨e ⁻¹' V, hV.preimage e.continuous, hx, fun y hy z hz => ?_⟩
    obtain ⟨q, hq, hf⟩ := hg (e y) hy (e z) hz
    let p : C(unitInterval, U) := ⟨e.symm ∘ q, e.symm.continuous.comp q.continuous⟩
    refine ⟨p, by simp [p], by simp [p], ?_, (he y z) ▸ hf⟩
    rw [curveLength_code_eq d e he, he, ← hq]
    congr 1
    ext t
    simp [p, extendCurve, Path.extend, Set.IccExtend]

theorem isLocalLengthMetric_of_regular {U : Window} (d : Distance U)
    (E : PositiveQMetric.ExtMetric U) (he : ∀ p, E p = d p)
    (hl : E.IsLength) (ht : IsHomeomorph E.pt) : IsLocalLengthMetric d :=
  isLocalLengthMetric_of_homeomorph d (ht.homeomorph E.pt)
    (fun x y => (he (x, y)).symm) hl

end CriticalFK.P02
