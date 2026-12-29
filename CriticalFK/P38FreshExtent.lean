import CriticalFK.P38ExtentTransport
import CriticalFK.P38FiniteRadius
import CriticalFK.P38RadiusShrink

/-! Fresh outer-size bounds at a deterministic generation. The outer
failure estimate is applied only when the parent radius is below a fixed
threshold, then transferred through the actual point branch. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10 P1093

def BranchOutside (n : ℕ) (r : ℝ) (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  ¬ points (pointState U c k 0 n).1 ⊆ ball (0 : ℂ) r

theorem measurable_branchOutside (hF : TwoValuedFamilySpec twoValuedFamily)
    (n : ℕ) (r : ℝ) : MeasurableLocalProperty (BranchOutside n r) := by
  intro W
  have hm := ((measurable_ambientPoint hF W n).fst
    (Lib.N25_1.measurableSet_le_window ⟨ball (0 : ℂ) r, isOpen_ball⟩)).compl
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window W)).inter hm using 1
  ext p
  by_cases hp : p.1 ≤ W
  · simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_ofPred_eq,
      hp, true_and, BranchOutside, ambientPoint_spec hp]
    rfl
  · simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hp, false_and]

def RadiusAtMost (t : ℝ) (R : (V : Window) → ℝ → Fld V → Prop)
    (U : Window) (c : ℝ) (k : Fld U) : Prop := conformalRadius U 0 ≤ t ∧ R U c k

theorem measurable_radiusAtMost (t : ℝ) {R : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) : MeasurableLocalProperty (RadiusAtMost t R) := by
  intro W
  have hm : Measurable (fun p : Window × ℝ × Fld W => conformalRadius p.1 0) :=
    measurable_conformalRadius.comp (measurable_fst.prodMk measurable_const)
  convert (hR W).inter (measurableSet_le hm measurable_const) using 1
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, RadiusAtMost]
  tauto

theorem point_event_uniform_bound (h : S43.U6_1a)
    {R : (V : Window) → ℝ → Fld V → Prop} (hR : MeasurableLocalProperty R)
    {u : ℝ≥0∞}
    (hfresh : ∀ V : Window, S43.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | R V d k} ≤ u)
    {U : Window} (hU : S43.BoundedDisk U) (hz : (0 : ℂ) ∈ points U) (c : ℝ) (n : ℕ) :
    (gffLaw U (fun _ => c)) (pointEvent R 0 n U c) ≤ u := by
  let T := fun (V : Window) (_ : ℝ) (_ : Fld V) => True
  have hT : MeasurableLocalProperty T := by
    intro W
    simpa only [T, and_true, preimage_ofPred_eq] using
      (measurable_fst (Lib.N25_1.measurableSet_le_window W) :
        MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W})
  have he := point_event_measure_le h.1 hR hT 1 u (B := U)
    (fun V hV _ hzV d => by
      letI := P202.isProbability_gff (P201.adm hV.2) d
      simpa only [one_mul, T, ofPred_true, measure_univ, mul_one] using hfresh V hV hzV d)
    hU le_rfl c hz n
  letI := P202.isProbability_gff (P201.adm hU.2) c
  simpa only [one_mul, pointEvent, T, ofPred_true, measure_univ, mul_one] using he

theorem containedPointCell_selected {U : Window} {A : Layer} {r : ℝ}
    (hz : (0 : ℂ) ∈ points (cell U A (cellIndexAt U A 0))) :
    ContainedPointCell U A 0 r ↔ points (cell U A (cellIndexAt U A 0)) ⊆ ball 0 r := by
  constructor
  · rintro ⟨i, hi, hb⟩
    rwa [P202.cell_unique hi hz] at hb
  · exact fun hb => ⟨_, hz, hb⟩

theorem fresh_branch_extent_le (h : S43.U6_1a) {M : ℝ} (hM : 0 ≤ M)
    {ε : ℝ≥0∞}
    (hbound : ∀ V : Window, S43.BoundedDisk V → ∀ z ∈ points V, ∀ c : ℝ,
      (gffLaw V (fun _ => c))
        {k | ¬ ContainedPointCell V (rootLayer V c k) z (M * conformalRadius V z)} ≤ ε)
    {U : Window} (hU : S43.BoundedDisk U) (hz : (0 : ℂ) ∈ points U)
    {a r : ℝ} (hr : M * a ≤ r) (ha : conformalRadius U 0 ≤ a) (c : ℝ) :
    (gffLaw U (fun _ => c)) {k | BranchOutside 1 r U c k} ≤ ε := by
  apply le_trans (measure_mono_ae ?_) (hbound U hU 0 hz c)
  filter_upwards [ae_pointAddress_valid h.1 hU c hz] with k hk hbad hgood
  apply hbad
  have hsel : (0 : ℂ) ∈ points (cell U (rootLayer U c k)
      (cellIndexAt U (rootLayer U c k) 0)) := by
    simpa only [pointState, pointAddress, nodeState, nodeLayer, P202.restrict_self] using (hk 1).2
  have hb := (containedPointCell_selected hsel).1 hgood
  have hh := hb.trans (ball_subset_ball ((mul_le_mul_of_nonneg_left ha hM).trans hr))
  simpa only [pointState, pointAddress, nodeState, nodeLayer, P202.restrict_self] using hh

theorem point_small_parent_extent_le (h : S43.U6_1a) {t r : ℝ} {u : ℝ≥0∞}
    (hfresh : ∀ V : Window, S43.BoundedDisk V → (0 : ℂ) ∈ points V →
      conformalRadius V 0 ≤ t → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | BranchOutside 1 r V d k} ≤ u)
    {U : Window} (hU : S43.BoundedDisk U) (hz : (0 : ℂ) ∈ points U) (c : ℝ) (n : ℕ) :
    (gffLaw U (fun _ => c)) {k | pointRadius U c 0 n k ≤ t ∧
      BranchOutside (n + 1) r U c k} ≤ u := by
  have hb := point_event_uniform_bound h
    (measurable_radiusAtMost t (measurable_branchOutside h.1 1 r))
    (fun V hV hzV d => by
      by_cases ht : conformalRadius V 0 ≤ t
      · simpa only [RadiusAtMost, ht, true_and] using hfresh V hV hzV ht d
      · simp only [RadiusAtMost, ht, false_and, ofPred_false, measure_empty, zero_le]) hU hz c n
  have he : pointEvent (RadiusAtMost t (BranchOutside 1 r)) 0 n U c =
      {k | pointRadius U c 0 n k ≤ t ∧ BranchOutside (n + 1) r U c k} := by
    ext k
    simp only [pointEvent, RadiusAtMost, BranchOutside, pointRadius, mem_ofPred_eq,
      ← pointState_add, Nat.add_comm 1 n]
  rwa [he] at hb

#print axioms fresh_branch_extent_le
#print axioms point_small_parent_extent_le
end CriticalFK.P38
