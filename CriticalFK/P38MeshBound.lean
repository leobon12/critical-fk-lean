import CriticalFK.P38AreaBudget
import CriticalFK.P38GrandchildBound
import CriticalFK.P38MeshProbability

/-! A two-generation large-cell estimate closes the disk mesh argument.
The estimate controls all cells, including those missed by any fixed
finite list of marked points. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

theorem nodeFunction_childSum (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (s : List ℕ) (U : Window) (c : ℝ) (k : Fld U) :
    nodeFunction (childSumFunction f) s U c k =
      ∑' i : ℕ, nodeFunction f (i :: s) U c k := by
  have he (i : ℕ) := nodeFunction_append f U c k [i] s
  by_cases hs : ActiveNode U c k s
  · simp only [ite_eq_left hs, List.singleton_append] at he
    simp only [nodeFunction, ite_eq_left hs, childSumFunction]
    exact tsum_congr fun i => (he i).symm
  · simp only [ite_eq_right hs, List.singleton_append] at he
    simp only [nodeFunction, ite_eq_right hs]
    exact tsum_zero.symm.trans (tsum_congr he).symm

theorem largeLevel_indicator_le (U : Window) (c : ℝ) (k : Fld U)
    (n : ℕ) {r ε : ℝ} (hr : r < ε) :
    (if LargeLevel U c k (n + 2) ε then (1 : ℝ≥0∞) else 0) ≤
      levelSum (fun s => nodeFunction (grandchildAlarm r) s U c k) n := by
  by_cases hl : LargeLevel U c k (n + 2) ε
  · rw [ite_eq_left hl]
    obtain ⟨t, ht, ha, hw⟩ := hl
    cases t with
    | nil => simp at ht
    | cons i t =>
      cases t with
      | nil => simp at ht
      | cons j s =>
        have hs : s.length = n := by simp only [List.length_cons] at ht; omega
        have hp : ActiveNode U c k (j :: s) := ha.1
        have hwide : LargeChild (nodeState U c k (j :: s)).1
            (nodeLayer U c k (j :: s)) r := ⟨i, hr.trans_le hw⟩
        have hone : nodeFunction (largeChildFunction r) (j :: s) U c k = 1 := by
          simp only [nodeFunction, ite_eq_left hp, largeChildFunction]
          exact ite_eq_left hwide
        calc
          _ = nodeFunction (largeChildFunction r) (j :: s) U c k := hone.symm
          _ ≤ ∑' i, nodeFunction (largeChildFunction r) (i :: s) U c k :=
            ENNReal.le_tsum (f := fun i : ℕ =>
              nodeFunction (largeChildFunction r) (i :: s) U c k) j
          _ = nodeFunction (grandchildAlarm r) s U c k :=
            (nodeFunction_childSum (largeChildFunction r) s U c k).symm
          _ ≤ _ := by
            exact ENNReal.le_tsum (f := fun t : TreeLevel n =>
              nodeFunction (grandchildAlarm r) t.1 U c k) ⟨s, hs⟩
  · simp only [ite_eq_right hl, zero_le]

theorem node_alarm_expectation_le (hF : TwoValuedFamilySpec twoValuedFamily)
    (r : ℝ) (K : ℝ≥0∞)
    (hb : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      (gffLaw V (fun _ => c)) {k | LargeChild V (rootLayer V c k) r} ≤
        K * volume (points V))
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (s : List ℕ) :
    (∫⁻ k, nodeFunction (grandchildAlarm r) s U c k ∂gffLaw U (fun _ => c)) ≤
      K ^ 2 * expectedNodeAreaSquare U c s := by
  have hf := measurableLocal_childSumFunction hF (measurableLocal_largeChildFunction hF r)
  have hg := measurableLocalFunction_mul measurableLocal_areaSquareFunction (K ^ 2)
  have hlocal (V : Window) (hV : P25.BoundedDisk V) (_hVU : V ≤ U) (d : ℝ) :
      (∫⁻ k, grandchildAlarm r V d k ∂gffLaw V (fun _ => d)) ≤
        ∫⁻ k, K ^ 2 * areaSquareFunction V d k ∂gffLaw V (fun _ => d) := by
    have : IsProbabilityMeasure (gffLaw V (fun _ => d)) :=
      P202.isProbability_gff (P201.adm hV.2) d
    simpa only [areaSquareFunction, lintegral_const, measure_univ, mul_one] using
      grandchild_expectation_le hF r K hb hV d
  have he := nodeFunction_expectation_le hF hf hg hlocal s U hU le_rfl c
  simp_rw [nodeFunction_mul] at he
  rw [lintegral_const_mul _ (measurable_localFunction_at
    (measurable_nodeFunction hF measurableLocal_areaSquareFunction s) U c)] at he
  exact he

theorem largeLevel_probability_le (hF : TwoValuedFamilySpec twoValuedFamily)
    (r : ℝ) (K : ℝ≥0∞)
    (hb : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      (gffLaw V (fun _ => c)) {k | LargeChild V (rootLayer V c k) r} ≤
        K * volume (points V))
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (n : ℕ)
    {ε : ℝ} (hr : r < ε) :
    (gffLaw U (fun _ => c)) {k | LargeLevel U c k (n + 2) ε} ≤
      K ^ 2 * levelSum (expectedNodeAreaSquare U c) n := by
  have hm : MeasurableSet {k | LargeLevel U c k (n + 2) ε} :=
    (measurable_const.prodMk measurable_id) (measurableSet_largeLevel hF U (n + 2) ε)
  have hf := measurableLocal_childSumFunction hF (measurableLocal_largeChildFunction hF r)
  calc
    _ = ∫⁻ k, (if LargeLevel U c k (n + 2) ε then (1 : ℝ≥0∞) else 0)
        ∂gffLaw U (fun _ => c) := by
      change _ = ∫⁻ k, {k | LargeLevel U c k (n + 2) ε}.indicator (fun _ => 1) k ∂_
      rw [lintegral_indicator hm, lintegral_const]
      simp
    _ ≤ ∫⁻ k, levelSum (fun s => nodeFunction (grandchildAlarm r) s U c k) n
        ∂gffLaw U (fun _ => c) := lintegral_mono fun k => largeLevel_indicator_le U c k n hr
    _ = ∑' s : TreeLevel n, ∫⁻ k, nodeFunction (grandchildAlarm r) s.1 U c k
        ∂gffLaw U (fun _ => c) :=
      lintegral_tsum fun s => (measurable_localFunction_at
        (measurable_nodeFunction hF hf s.1) U c).aemeasurable
    _ ≤ ∑' s : TreeLevel n, K ^ 2 * expectedNodeAreaSquare U c s.1 :=
      ENNReal.tsum_le_tsum fun s => node_alarm_expectation_le hF r K hb hU c s.1
    _ = _ := ENNReal.tsum_mul_left

theorem s43_tendsto_largeLevel_probability (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (gffLaw U (fun _ => c)) {k | LargeLevel U c k n ε}) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := s43_largeChild_probability_bound h
  let K := ENNReal.ofReal (C / (ε / 2) ^ 2)
  have hK : K ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hb (V : Window) (hV : P25.BoundedDisk V) (d : ℝ) :
      (gffLaw V (fun _ => d)) {k | LargeChild V (rootLayer V d k) (ε / 2)} ≤
        K * volume (points V) := hC V hV d _ (by positivity)
  apply (tendsto_add_atTop_iff_nat 3).1
  have ht := ENNReal.Tendsto.const_mul (tendsto_expected_generation_area h.1 hU c)
    (Or.inr hK)
  simp only [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le)
  intro n
  exact largeLevel_probability_le h.1 (ε / 2) K hb hU c (n + 1) (by linarith)

theorem NestedDisk_of (h : CriticalFK.S43.U6_1a) : CriticalFK.S43.NestedDisk :=
  s43_nestedDisk_of_level_prob h fun _ hU _ hε => s43_tendsto_largeLevel_probability h hU 0 hε

#print axioms NestedDisk_of

end CriticalFK.P38
