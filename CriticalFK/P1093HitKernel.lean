import CriticalFK.P1093Cylinders

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1093
open S10 P38

/-- The full observed layer may select the next domain. Proportional fresh
probabilities are preserved without an independence claim about its geometry. -/
theorem pointChild_probability_mul (hF : TwoValuedFamilySpec twoValuedFamily)
    {R S : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (hS : MeasurableLocalProperty S)
    {p : ℝ≥0∞} (hpt : p ≠ ∞)
    (hp : ∀ V : Window, P25.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | R V d k} =
        p * (gffLaw V (fun _ => d)) {k | S V d k})
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (hz : (0 : ℂ) ∈ points U) :
    (gffLaw U (fun _ => c)) {k | PointChild R 0 U c k} =
      p * (gffLaw U (fun _ => c)) {k | PointChild S 0 U c k} := by
  let P := (gffLaw U (fun _ => c)).map (fun k => (k, rootLayer U c k))
  have hP := (rootLayer_map hF hU c).2
  have : IsProbabilityMeasure P := hP.1
  have hUa := P202.admissible_of_dirichlet (Or.inl hU)
  have hne := P202.ne_univ_of_dirichlet (Or.inl hU)
  have h0 : ∀ᵐ x ∂P, (0 : ℂ) ∉ x.2.trace :=
    measure_eq_zero_iff_ae_notMem.1 (P214.trace_null hUa hne hP hz)
  have he : ∀ᵐ x ∂P,
      P202.fibre U P x.2 (Prod.mk x.2 ⁻¹' pointRest R U 0) =
        p * P202.fibre U P x.2 (Prod.mk x.2 ⁻¹' pointRest S U 0) := by
    filter_upwards [h0, hP.2.2.1, P202.fibre_cell hUa hP] with x hx hv hf
    obtain ⟨i, hi⟩ := P202.exists_cell (V := U) (A := x.2) ⟨hz, hx⟩
    have hI := P202.index_of_mem hi
    have hV := boundedDisk_cell hU hv.1 hv.2.2.1 hI
    have hset (T : (V : Window) → ℝ → Fld V → Prop) :
        Prod.mk x.2 ⁻¹' pointRest T U 0 =
          restrictField (cell U x.2 i) ⁻¹' {k | T (cell U x.2 i) (x.2.label i) k} := by
      ext k
      constructor
      · rintro ⟨j, hj, hk⟩
        rwa [P202.cell_unique hj hi] at hk
      · exact fun hk => ⟨i, hi, hk⟩
    rw [hset R, hset S,
      ← Measure.map_apply (Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i))
        (localProperty_at hR _ _),
      ← Measure.map_apply (Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i))
        (localProperty_at hS _ _), hf i hI]
    exact hp _ hV hi _
  change (gffLaw U (fun _ => c)) {k | (rootLayer U c k, k) ∈ pointRest R U 0} =
    p * (gffLaw U (fun _ => c)) {k | (rootLayer U c k, k) ∈ pointRest S U 0}
  rw [measure_graph_fibre (measurable_rootLayer hF U c) (P := P) rfl
      (measurableSet_pointRest hR U 0),
    measure_graph_fibre (measurable_rootLayer hF U c) (P := P) rfl
      (measurableSet_pointRest hS U 0),
    lintegral_congr_ae he, lintegral_const_mul' _ _ hpt]

def FirstHit (a : ℝ) (R : (V : Window) → ℝ → Fld V → Prop) :
    ℕ → (U : Window) → ℝ → Fld U → Prop
  | 0, U, c, k => conformalRadius U 0 ≤ a ∧ R U c k
  | j + 1, U, c, k => a < conformalRadius U 0 ∧ PointChild (FirstHit a R j) 0 U c k

theorem measurable_firstHit (hF : TwoValuedFamilySpec twoValuedFamily)
    (a : ℝ) {R : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (j : ℕ) :
    MeasurableLocalProperty (FirstHit a R j) := by
  induction j with
  | zero =>
    intro W
    have hr := measurable_conformalRadius.comp
      (measurable_fst.prodMk (measurable_const (a := (0 : ℂ))) :
        Measurable fun p : Window × ℝ × Fld W => (p.1, (0 : ℂ)))
    convert (measurableSet_le hr measurable_const).inter (hR W) using 1
    ext p
    simp only [FirstHit, mem_inter_iff, mem_ofPred_eq]
    tauto
  | succ j ih =>
    intro W
    have hr := measurable_conformalRadius.comp
      (measurable_fst.prodMk (measurable_const (a := (0 : ℂ))) :
        Measurable fun p : Window × ℝ × Fld W => (p.1, (0 : ℂ)))
    convert (measurableSet_lt measurable_const hr).inter
      (measurable_pointChild hF ih 0 W) using 1
    ext p
    simp only [FirstHit, mem_inter_iff, mem_ofPred_eq]
    tauto

theorem firstHit_probability_mul (hF : TwoValuedFamilySpec twoValuedFamily)
    (a : ℝ) {R S : (V : Window) → ℝ → Fld V → Prop}
    (hR : MeasurableLocalProperty R) (hS : MeasurableLocalProperty S)
    {p : ℝ≥0∞} (hpt : p ≠ ∞)
    (hp : ∀ V : Window, P25.BoundedDisk V → (0 : ℂ) ∈ points V → ∀ d : ℝ,
      (gffLaw V (fun _ => d)) {k | R V d k} =
        p * (gffLaw V (fun _ => d)) {k | S V d k})
    (j : ℕ) {U : Window} (hU : P25.BoundedDisk U) (c : ℝ)
    (hz : (0 : ℂ) ∈ points U) :
    (gffLaw U (fun _ => c)) {k | FirstHit a R j U c k} =
      p * (gffLaw U (fun _ => c)) {k | FirstHit a S j U c k} := by
  induction j generalizing U c with
  | zero =>
    by_cases hr : conformalRadius U 0 ≤ a
    · simpa only [FirstHit, hr, true_and] using hp U hU hz c
    · simp only [FirstHit, hr, false_and, ofPred_false, measure_empty, mul_zero]
  | succ j ih =>
    by_cases hr : a < conformalRadius U 0
    · simp only [FirstHit, hr, true_and]
      exact pointChild_probability_mul hF (measurable_firstHit hF a hR j)
        (measurable_firstHit hF a hS j) hpt (fun V hV hzV d => ih hV d hzV) hU c hz
    · simp only [FirstHit, hr, false_and, ofPred_false, measure_empty, mul_zero]

def CrossAt (a : ℝ) (j : ℕ) (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  conformalRadius (pointState U c k 0 j).1 0 ≤ a ∧
    ∀ i < j, a < conformalRadius (pointState U c k 0 i).1 0

theorem localProperty_shift (R : (V : Window) → ℝ → Fld V → Prop)
    (U : Window) (c : ℝ) (k : Fld U) (m n : ℕ) :
    R (pointState (pointState U c k 0 n).1 (pointState U c k 0 n).2
        (restrictField (pointState U c k 0 n).1 k) 0 m).1
      (pointState (pointState U c k 0 n).1 (pointState U c k 0 n).2
        (restrictField (pointState U c k 0 n).1 k) 0 m).2
      (restrictField (pointState (pointState U c k 0 n).1 (pointState U c k 0 n).2
        (restrictField (pointState U c k 0 n).1 k) 0 m).1
        (restrictField (pointState U c k 0 n).1 k)) ↔
    R (pointState U c k 0 (m + n)).1 (pointState U c k 0 (m + n)).2
      (restrictField (pointState U c k 0 (m + n)).1 k) := by
  have hr := P202.restrict_restrict (pointState_antitone U c k 0 (Nat.zero_le n))
    (pointState_antitone (pointState U c k 0 n).1 (pointState U c k 0 n).2
      (restrictField (pointState U c k 0 n).1 k) 0 (Nat.zero_le m)) k
  refine (Iff.of_eq (congrArg (R _
    (pointState (pointState U c k 0 n).1 (pointState U c k 0 n).2
      (restrictField (pointState U c k 0 n).1 k) 0 m).2) hr)).trans ?_
  exact Iff.of_eq (congrArg (fun q : Window × ℝ => R q.1 q.2 (restrictField q.1 k))
    (pointState_add U c k 0 m n).symm)

theorem firstHit_iff (a : ℝ) (R : (V : Window) → ℝ → Fld V → Prop)
    (j : ℕ) {U : Window} {c : ℝ} {k : Fld U}
    (hz : ∀ i, (0 : ℂ) ∈ points (pointState U c k 0 i).1) :
    FirstHit a R j U c k ↔ CrossAt a j U c k ∧
      R (pointState U c k 0 j).1 (pointState U c k 0 j).2
        (restrictField (pointState U c k 0 j).1 k) := by
  induction j generalizing U c with
  | zero => simp [FirstHit, CrossAt, pointState, pointAddress, nodeState, P202.restrict_self]
  | succ j ih =>
    rw [FirstHit, pointChild_iff (hz 1), ih (fun i => by
      simpa only [← pointState_add] using hz (i + 1))]
    rw [localProperty_shift R U c k j 1]
    simp only [CrossAt, ← pointState_add]
    constructor
    · rintro ⟨h0, ⟨hj, ht⟩, hR⟩
      refine ⟨⟨hj, ?_⟩, hR⟩
      intro i hi
      cases i with
      | zero => exact h0
      | succ i => exact ht i (by omega)
    · rintro ⟨⟨hj, ht⟩, hR⟩
      exact ⟨ht 0 (Nat.zero_lt_succ j), ⟨hj, fun i hi => ht (i + 1) (by omega)⟩, hR⟩

#print axioms firstHit_probability_mul
end CriticalFK.P1093
