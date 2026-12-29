import CriticalFK.P38PointProbability
import CriticalFK.P38PointRadius
import CriticalFK.P38RenewalBound

/-! Fresh radius estimates give bounds for each transition of the point
branch, even after its domain and boundary height have become random. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

def RadiusBand (z : ℂ) (a b : ℝ) (V : Window) (_c : ℝ) (_k : Fld V) : Prop :=
  a ≤ conformalRadius V z ∧ conformalRadius V z < b

def RadiusJump (z : ℂ) (a b t : ℝ) (V : Window) (c : ℝ) (k : Fld V) : Prop :=
  RadiusBand z a b V c k ∧ SmallPointCell V (rootLayer V c k) z t

theorem measurable_radiusBand (z : ℂ) (a b : ℝ) :
    MeasurableLocalProperty (RadiusBand z a b) := by
  intro W
  have hm : Measurable fun p : Window × ℝ × Fld W => conformalRadius p.1 z :=
    measurable_conformalRadius.comp (measurable_fst.prodMk measurable_const)
  exact (measurable_fst (Lib.N25_1.measurableSet_le_window W)).inter
    ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const))

theorem measurable_radiusJump (hF : TwoValuedFamilySpec twoValuedFamily)
    (z : ℂ) (a b t : ℝ) : MeasurableLocalProperty (RadiusJump z a b t) := by
  intro W
  have hm := (measurable_fst.prodMk (P202.measurable_firstLayer hF W))
    (measurableSet_smallPointCell z t)
  convert (measurable_radiusBand z a b W).inter hm using 1
  ext p
  by_cases hp : p.1 ≤ W
  · simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, hp, true_and,
      RadiusJump, P202.firstLayer_of_le hp]
  · simp only [mem_ofPred_eq, mem_inter_iff, hp, false_and]

theorem pointEvent_radiusBand (z : ℂ) (a b : ℝ) (n : ℕ) (U : Window) (c : ℝ) :
    pointEvent (RadiusBand z a b) z n U c =
      {k | a ≤ pointRadius U c z n k ∧ pointRadius U c z n k < b} := rfl

theorem pointEvent_radiusJump_ae (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U)
    (a b t : ℝ) (n : ℕ) :
    pointEvent (RadiusJump z a b t) z n U c =ᵐ[gffLaw U (fun _ => c)]
      {k | a ≤ pointRadius U c z n k ∧ pointRadius U c z n k < b ∧
        pointRadius U c z (n + 1) k < t} := by
  filter_upwards [ae_pointAddress_valid hF hU c hz] with k hk
  apply propext
  change ((a ≤ pointRadius U c z n k ∧ pointRadius U c z n k < b) ∧
    SmallPointCell _ _ z t) ↔ _
  rw [pointRadius_succ_event (hk (n + 1)).2]
  exact and_assoc

theorem point_radius_transition_bound (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U)
    (a b t : ℝ) (u v : ℝ≥0∞)
    (hfresh : ∀ V : Window, S43.BoundedDisk V → z ∈ points V → ∀ d : ℝ,
      a ≤ conformalRadius V z → conformalRadius V z < b →
        u * (gffLaw V (fun _ => d))
          {k | SmallPointCell V (rootLayer V d k) z t} ≤ v)
    (n : ℕ) :
    u * (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z n k ∧
      pointRadius U c z n k < b ∧ pointRadius U c z (n + 1) k < t} ≤
    v * (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z n k ∧
      pointRadius U c z n k < b} := by
  have he := point_event_measure_le h.1 (measurable_radiusJump h.1 z a b t)
    (measurable_radiusBand z a b) u v (B := U) (z := z) (fun V hV _ hz d => by
      have : IsProbabilityMeasure (gffLaw V (fun _ => d)) :=
        P202.isProbability_gff (P201.adm hV.2) d
      by_cases hv : a ≤ conformalRadius V z ∧ conformalRadius V z < b
      · simpa only [RadiusJump, RadiusBand, hv, true_and, Set.setOf_true, measure_univ,
          mul_one] using hfresh V hV hz d hv.1 hv.2
      · simp only [RadiusJump, RadiusBand, hv, false_and, Set.setOf_false, measure_empty,
          mul_zero, le_refl]) hU le_rfl c hz n
  rw [measure_congr (pointEvent_radiusJump_ae h.1 hU c hz a b t n),
    pointEvent_radiusBand] at he
  exact he

theorem point_radius_exit_bound (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U)
    (a b : ℝ) (p : ℝ≥0∞)
    (hfresh : ∀ V : Window, S43.BoundedDisk V → z ∈ points V → ∀ d : ℝ,
      a ≤ conformalRadius V z → conformalRadius V z < b →
        p ≤ (gffLaw V (fun _ => d))
          {k | SmallPointCell V (rootLayer V d k) z a})
    (n : ℕ) :
    p * (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z n k ∧
      pointRadius U c z n k < b} ≤
    (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z n k ∧
      pointRadius U c z n k < b ∧ pointRadius U c z (n + 1) k < a} := by
  have he := point_event_measure_le h.1 (measurable_radiusBand z a b)
    (measurable_radiusJump h.1 z a b a) p 1 (B := U) (z := z) (fun V hV _ hz d => by
      have : IsProbabilityMeasure (gffLaw V (fun _ => d)) :=
        P202.isProbability_gff (P201.adm hV.2) d
      by_cases hv : a ≤ conformalRadius V z ∧ conformalRadius V z < b
      · simpa only [RadiusJump, RadiusBand, hv, true_and, Set.setOf_true, measure_univ,
          mul_one, one_mul] using hfresh V hV hz d hv.1 hv.2
      · simp only [RadiusJump, RadiusBand, hv, false_and, Set.setOf_false, measure_empty,
          mul_zero, one_mul, le_refl]) hU le_rfl c hz n
  rw [measure_congr (pointEvent_radiusJump_ae h.1 hU c hz a b a n),
    pointEvent_radiusBand, one_mul] at he
  exact he

#print axioms point_radius_transition_bound
#print axioms point_radius_exit_bound

end CriticalFK.P38
