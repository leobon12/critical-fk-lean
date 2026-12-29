import CriticalFK.P1093HitKernel
import CriticalFK.P1093Outline
import CriticalFK.P38PointRadius

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1093
open S10 P38 P1022

theorem stoppedState_eq (a : ℝ) (U : Window) (c : ℝ) (k : Fld U) (j : ℕ) :
    stoppedState a U c k j = pointState U c k 0 (radiusStop a U c k + 1 + j) := rfl

theorem crossAt_iff_radiusStop {a : ℝ} {U : Window} {c : ℝ} {k : Fld U}
    (he : ∃ j, conformalRadius (pointState U c k 0 j).1 0 ≤ a) (j : ℕ) :
    CrossAt a j U c k ↔ radiusStop a U c k = j := by
  simp only [radiusStop, dif_pos he, Nat.find_eq_iff, not_le, CrossAt]

theorem crossAt_unique {a : ℝ} {U : Window} {c : ℝ} {k : Fld U} {i j : ℕ}
    (hi : CrossAt a i U c k) (hj : CrossAt a j U c k) : i = j := by
  exact (crossAt_iff_radiusStop ⟨i, hi.1⟩ i).1 hi |>.symm.trans
    ((crossAt_iff_radiusStop ⟨i, hi.1⟩ j).1 hj)

theorem ae_radius_crossing (hF : S43.U6_1a) {a : ℝ} (ha : 0 < a)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∃ j,
      conformalRadius (pointState U c k 0 j).1 0 ≤ a := by
  filter_upwards [ae_pointRadius_tendsto_zero hF hU c hz] with k hk
  obtain ⟨j, hj⟩ := (hk.eventually_lt_const ha).exists
  exact ⟨j, hj.le⟩

theorem pointChild_at_iff (R : (V : Window) → ℝ → Fld V → Prop)
    (j : ℕ) {U : Window} {c : ℝ} {k : Fld U}
    (hz : (0 : ℂ) ∈ points (pointState U c k 0 (j + 1)).1) :
    PointChild R 0 (pointState U c k 0 j).1 (pointState U c k 0 j).2
      (restrictField (pointState U c k 0 j).1 k) ↔
    R (pointState U c k 0 (j + 1)).1 (pointState U c k 0 (j + 1)).2
      (restrictField (pointState U c k 0 (j + 1)).1 k) := by
  have hz' : (0 : ℂ) ∈ points (pointState (pointState U c k 0 j).1
      (pointState U c k 0 j).2 (restrictField (pointState U c k 0 j).1 k) 0 1).1 := by
    simpa only [← pointState_add, Nat.add_comm 1 j] using hz
  rw [pointChild_iff (R := R) hz', localProperty_shift R U c k 1 j,
    Nat.add_comm 1 j]

/-- Summing over the first crossing keeps all past radius tests in the
record. The additional child is sampled before evaluating the fresh event. -/
theorem stopped_probability (hF : S43.U6_1a) {a : ℝ} (ha : 0 < a)
    {R : (V : Window) → ℝ → Fld V → Prop} (hR : MeasurableLocalProperty R)
    {p : ℝ≥0∞} (hpt : p ≠ ∞)
    (hp : ∀ V : Window, P25.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | R V d k} = p)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    (gffLaw U (fun _ => c)) {k | R (stoppedState a U c k 0).1
      (stoppedState a U c k 0).2 (restrictField (stoppedState a U c k 0).1 k)} = p := by
  let μ := gffLaw U (fun _ => c)
  let T := fun (V : Window) (_ : ℝ) (_ : Fld V) => True
  let Q := PointChild R 0
  have hT : MeasurableLocalProperty T := by
    intro W
    have hm : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} :=
      measurable_fst (Lib.N25_1.measurableSet_le_window W)
    convert hm using 1
    ext p
    exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have hQ := measurable_pointChild hF.1 hR 0
  let A := fun j => {k : Fld U | FirstHit a Q j U c k}
  let B := fun j => {k : Fld U | FirstHit a T j U c k}
  have hv := ae_pointAddress_valid hF.1 hU c hz
  have hc := ae_radius_crossing hF ha hU c hz
  have hA (j : ℕ) : MeasurableSet (A j) :=
    localProperty_at (measurable_firstHit hF.1 a hQ j) U c
  have hB (j : ℕ) : MeasurableSet (B j) :=
    localProperty_at (measurable_firstHit hF.1 a hT j) U c
  have hdis (S : (V : Window) → ℝ → Fld V → Prop) :
      Pairwise (fun i j => AEDisjoint μ {k | FirstHit a S i U c k}
        {k | FirstHit a S j U c k}) := by
    intro i j hij
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hv] with k hk hboth
    exact hij (crossAt_unique
      ((firstHit_iff a S i (fun n => (hk n).2)).1 hboth.1).1
      ((firstHit_iff a S j (fun n => (hk n).2)).1 hboth.2).1)
  have hprob (j : ℕ) : μ (A j) = p * μ (B j) := by
    apply firstHit_probability_mul hF.1 a hQ hT hpt _ j hU c hz
    intro V hV hzV d
    letI := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hV)) d
    have hh := pointRest_probability hF.1 hV d hzV hR (p := fun _ => p)
      (fun W hW hzW e => hp W hW hzW e)
    change (gffLaw V (fun _ => d)) {k | PointChild R 0 V d k} = _ at hh
    simpa only [T, ofPred_true, measure_univ, mul_one, ← add_mul,
      one_div, ENNReal.inv_two_add_inv_two, one_mul] using hh
  have hfull : μ (⋃ j, B j) = 1 := by
    letI := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hU)) c
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [hv, hc] with k hk he
    apply propext
    simp only [mem_univ, iff_true, mem_iUnion]
    refine ⟨radiusStop a U c k, ?_⟩
    exact (firstHit_iff a T _ (fun n => (hk n).2)).2
      ⟨(crossAt_iff_radiusStop he _).2 rfl, trivial⟩
  have hread : μ {k | R (stoppedState a U c k 0).1 (stoppedState a U c k 0).2
      (restrictField (stoppedState a U c k 0).1 k)} = μ (⋃ j, A j) := by
    apply measure_congr
    filter_upwards [hv, hc] with k hk he
    apply propext
    simp only [mem_ofPred_eq, mem_iUnion, A]
    constructor
    · intro hr
      refine ⟨radiusStop a U c k, (firstHit_iff a Q _ (fun n => (hk n).2)).2
        ⟨(crossAt_iff_radiusStop he _).2 rfl, ?_⟩⟩
      exact (pointChild_at_iff R _ (hk (_ + 1)).2).2 hr
    · rintro ⟨j, hj⟩
      obtain ⟨hj, hr⟩ := (firstHit_iff a Q j (fun n => (hk n).2)).1 hj
      have ht := (crossAt_iff_radiusStop he j).1 hj
      subst j
      exact (pointChild_at_iff R _ (hk (_ + 1)).2).1 hr
  calc
    _ = μ (⋃ j, A j) := hread
    _ = ∑' j, μ (A j) := measure_iUnion₀ (hdis Q) (fun j => (hA j).nullMeasurableSet)
    _ = ∑' j, p * μ (B j) := tsum_congr hprob
    _ = p * ∑' j, μ (B j) := ENNReal.tsum_mul_left
    _ = p * μ (⋃ j, B j) := congrArg (p * ·)
      (measure_iUnion₀ (hdis T) (fun j => (hB j).nullMeasurableSet)).symm
    _ = p := by rw [hfull, mul_one]

theorem stoppedCylinders_of : StoppedCylinders := by
  intro hF a ha R _ c n s
  let t : ℕ → Bool := fun i => if hi : i < n then s ⟨i, hi⟩ else false
  have hz : (0 : ℂ) ∈ points (P203.fieldBall R) := by
    rw [P203.points_fieldBall]
    exact Metric.mem_ball_self (by positivity)
  have hh := stopped_probability hF ha (measurable_cylinder hF.1 t n)
    (by finiteness : (1 / 2 : ℝ≥0∞) ^ n ≠ ∞)
    (fun V hV hzV d => cylinder_probability hF.1 n t hV hzV d)
    (P203.fieldBall_boundedDisk R) c hz
  convert hh using 1
  congr 1
  ext k
  change (∀ i : Fin n, _) ↔ Cylinder t n _ _ _
  simp only [Cylinder, stoppedState_eq, Nat.add_zero,
    ← pointState_add, step]
  constructor
  · intro h i hi
    simpa only [t, dif_pos hi, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h ⟨i, hi⟩
  · intro h i
    simpa only [t, dif_pos i.isLt, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h i i.isLt

#print axioms stoppedCylinders_of
end CriticalFK.P1093
