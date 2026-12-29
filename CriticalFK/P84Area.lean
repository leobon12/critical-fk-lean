import CriticalFK.P84Triangle
import CriticalFK.P70FlagHausdorff
import CriticalFK.S03StatementsRings

/-! Area and measurability on the flag sphere: the second clause. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P84
open ST1 S03
variable {n : ℕ+}

theorem inclusion_continuous (σ : Rotation n) (t : Flag n) : Continuous (flagInclusion σ t) :=
  continuous_quotient_mk'.comp (Continuous.prodMk continuous_const continuous_id)

instance sphere_locally (σ : Rotation n) : LocallyConnectedSpace (FlagSphere σ) :=
  (isQuotientMap_quotient_mk' (s := Relation.EqvGen.setoid (FlagGluing σ))).isCoinducing.locallyConnectedSpace

theorem area_apply (σ : Rotation n) {S : Set (FlagSphere σ)} (hS : MeasurableSet S) :
    area σ S = (4 * (n : ℝ≥0∞))⁻¹ * ∑ t : Flag n, triangleArea (flagInclusion σ t ⁻¹' S) := by
  unfold area
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun t _ =>
    Measure.map_apply (inclusion_continuous σ t).measurable hS

theorem flag_card (n : ℕ+) : Fintype.card (Flag n) = 4 * (n : ℕ) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem area_le_one (σ : Rotation n) {S : Set (FlagSphere σ)} (hS : MeasurableSet S) :
    area σ S ≤ 1 := by
  rw [area_apply σ hS]
  have h : ∑ t : Flag n, triangleArea (flagInclusion σ t ⁻¹' S) ≤ 4 * (n : ℝ≥0∞) := by
    refine (Finset.sum_le_sum fun t _ => prob_le_one).trans ?_
    rw [Finset.sum_const, Finset.card_univ, flag_card, nsmul_eq_mul, mul_one]
    push_cast; exact le_rfl
  exact (mul_le_mul_right h _).trans (ENNReal.inv_mul_le_one _)

theorem segment_continuous (E : Finset (Edge n)) (t : Flag n) : Continuous (segmentPoint E t) := by
  unfold segmentPoint
  split_ifs
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Continuous.subtype_mk (by fun_prop) _

theorem trace_closed (M : Decorated n) (L : Interface M.1.val M.2) :
    IsClosed (interfaceTrace M.1.val M.2 L) := by
  have := P70.flagSphere_t2 M.1.val
  have e : interfaceTrace M.1.val M.2 L = ⋃ t ∈ {t : Flag n |
      (interfaceGraph M.1.val M.2).connectedComponentMk t = L},
      range fun s => flagInclusion M.1.val t (segmentPoint M.2 t s) := by
    ext x
    simp only [mem_iUnion, mem_range, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨t, ht, s, rfl⟩; exact ⟨t, ht, s, rfl⟩
    · rintro ⟨t, ht, s, rfl⟩; exact ⟨t, ht, s, rfl⟩
  rw [e]
  exact (Set.toFinite _).isClosed_biUnion fun t _ => (isCompact_range
    ((inclusion_continuous M.1.val t).comp (segment_continuous M.2 t))).isClosed

theorem trace_null (M : Decorated n) (L : Interface M.1.val M.2) :
    area M.1.val (interfaceTrace M.1.val M.2 L) = 0 := by
  rw [area_apply _ (trace_closed M L).measurableSet, Finset.sum_eq_zero, mul_zero]
  intro u _
  refine measure_mono_null (t := {p : Triangle | p.val.2 = 1/3} ∪ {p | p.val.1 + p.val.2 = 1/3}) ?_
    (measure_union_null face_line_null vertex_line_null)
  rintro p ⟨t, -, s, hs⟩
  have h : p = segmentPoint M.2 t s := congrArg (barycentricProjection M.1.val) hs
  unfold segmentPoint at h
  split_ifs at h with ho
  · left; rw [h]; rfl
  · right; rw [h]; change s.val/3 + (1 - s.val)/3 = 1/3; ring

theorem blueSide_open (M : Decorated n) (L : Interface M.1.val M.2) : IsOpen (blueSide M L) :=
  (trace_closed M L).isOpen_compl.connectedComponentIn

theorem area_clause (M : Decorated n) (L : Interface M.1.val M.2) :
    MeasurableSet (blueSide M L) ∧ 0 ≤ blueArea M L ∧ blueArea M L ≤ 1 ∧
      area M.1.val (interfaceTrace M.1.val M.2 L) = 0 :=
  ⟨(blueSide_open M L).measurableSet, ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact area_le_one _ (blueSide_open M L).measurableSet),
    trace_null M L⟩

#print axioms area_clause
end CriticalFK.P84
