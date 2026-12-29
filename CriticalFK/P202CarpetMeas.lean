import CriticalFK.P202Measurable
import CriticalFK.S10StatementsField
import IGBlueprint.Lib.N25_1Positive

/-! P202: the event that the carpet of `n` full layers meets an open set is measurable, jointly in the domain, the
height and the field of a fixed larger domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped ENNReal

namespace CriticalFK.P202
open S10

theorem restrict_restrict {U V W : Window} (hVU : V ≤ U) (hWV : W ≤ V) (h : Fld U) :
    restrictField W (restrictField V h) = restrictField W h := by
  refine ContinuousLinearMap.ext fun (φ : Test W) => ?_
  show restrictField W (restrictField V h) φ = restrictField W h φ
  rw [Lib.N2_3R.restrictField_apply hWV, Lib.N2_3R.restrictField_apply hVU,
    Lib.N2_3R.restrictField_apply (hWV.trans hVU), Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hWV)]

theorem restrict_self {U : Window} (h : Fld U) : restrictField U h = h := by
  refine ContinuousLinearMap.ext fun (φ : Test U) => ?_
  show restrictField U h φ = h φ
  rw [Lib.N2_3R.restrictField_apply le_rfl, Lib.N2_3.asTest_self]

theorem meas_hit_window {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {V : Window | (O ∩ points V).Nonempty} := by
  have e : {V : Window | (O ∩ points V).Nonempty} =
      ⋃ n : ℕ, ⋃ (_ : rationalPoint n ∈ O), {V : Window | rationalPoint n ∈ points V} := by
    ext V
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := denseRange_rationalPoint.exists_mem_open (hO.inter V.isOpen) h
      exact ⟨n, hn.1, hn.2⟩
    · rintro ⟨n, h1, h2⟩; exact ⟨_, h1, h2⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
  exact (Measurable.prodMk (measurable_id (α := Window)) (measurable_const (a := rationalPoint n))) MoT.S05M2.meas_mem

theorem meas_miss_window {O : Set ℂ} (hO : IsOpen O) : MeasurableSet {V : Window | (O \ points V).Nonempty} :=
  MeasurableSpace.measurableSet_generateFrom ⟨O, hO, rfl⟩

/-- Rational balls. -/
def qBall (i : ℕ × ℕ) : Set ℂ := ball (rationalPoint i.1) (1 / ((i.2 : ℝ) + 1))

theorem exists_qBall {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) : ∃ i, z ∈ qBall i ∧ qBall i ⊆ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n, hn⟩ := denseRange_rationalPoint.exists_mem_open (isOpen_ball (x := z) (ε := 1 / ((k : ℝ) + 1)))
    ⟨z, mem_ball_self Nat.one_div_pos_of_nat⟩
  refine ⟨(n, k), by rw [qBall, mem_ball, dist_comm]; exact hn, fun w hw => hb ?_⟩
  have h1 : dist w (rationalPoint n) < 1 / ((k : ℝ) + 1) := hw
  have h2 : dist (rationalPoint n) z < 1 / ((k : ℝ) + 1) := hn
  rw [mem_ball]
  linarith [dist_triangle w (rationalPoint n) z]

theorem frontier_hit {V : Window} {O : Set ℂ} (hO : IsOpen O) : (frontier (points V) ∩ O).Nonempty ↔
    ∃ i, qBall i ⊆ O ∧ (qBall i ∩ points V).Nonempty ∧ (qBall i \ points V).Nonempty := by
  constructor
  · rintro ⟨z, hz, hzO⟩
    obtain ⟨i, hi, hiO⟩ := exists_qBall hO hzO
    rw [(show IsOpen (points V) from V.isOpen).frontier_eq] at hz
    exact ⟨i, hiO, _root_.mem_closure_iff.1 hz.1 _ isOpen_ball hi, ⟨z, hi, hz.2⟩⟩
  · rintro ⟨i, hiO, h1, ⟨w, hw, hwV⟩⟩
    have hc : IsPreconnected (qBall i) := (convex_ball _ _).isPreconnected
    by_contra hn
    have h2 : Disjoint (qBall i) (frontier (points V)) :=
      Set.disjoint_left.2 fun z hz hzf => hn ⟨z, hzf, hiO hz⟩
    have h3 := hc.subset_or_subset V.isOpen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_right (compl_subset_compl.2 subset_closure)) (fun z hz => by
        by_cases h : z ∈ points V
        · exact Or.inl h
        · refine Or.inr fun hc => h2.le_bot ⟨hz, ?_⟩
          rw [(show IsOpen (points V) from V.isOpen).frontier_eq]; exact ⟨hc, h⟩)
    rcases h3 with h3 | h3
    · exact hwV (h3 hw)
    · obtain ⟨v, hv, hvV⟩ := h1
      exact h3 hv (subset_closure hvV)

/-- The first layer, as a function of the domain, the height and the field of the large domain. -/
def firstLayer (U : Window) (p : Window × ℝ × Fld U) : Layer :=
  open Classical in
  if p.1 ≤ U then twoValued p.1 p.2.1 (2 * heightGap) (2 * heightGap) (restrictField p.1 p.2.2) else emptyLayer

theorem measurable_firstLayer (hF : TwoValuedFamilySpec twoValuedFamily) (U : Window) : Measurable (firstLayer U) := by
  have h := hF.2 U
  have h1 : Measurable fun p : Window × ℝ × Fld U => (p.1, p.2.1, 2 * heightGap, 2 * heightGap, p.2.2) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd))))
  exact h.comp h1

theorem firstLayer_of_le {U : Window} {p : Window × ℝ × Fld U} (h : p.1 ≤ U) :
    firstLayer U p = twoValued p.1 p.2.1 (2 * heightGap) (2 * heightGap) (restrictField p.1 p.2.2) := by
  unfold firstLayer; rw [ite_eq_left h]

theorem fullCarpet_succ (n : ℕ) (V : Window) (c : ℝ) (h : Fld V) : fullCarpet (n + 1) V c h =
    closure ((twoValued V c (2 * heightGap) (2 * heightGap) h).trace ∪
      ⋃ i : ℕ, ⋃ (_ : CellIndex V (twoValued V c (2 * heightGap) (2 * heightGap) h) i),
        fullCarpet n (cell V (twoValued V c (2 * heightGap) (2 * heightGap) h) i)
          ((twoValued V c (2 * heightGap) (2 * heightGap) h).label i)
          (restrictField (cell V (twoValued V c (2 * heightGap) (2 * heightGap) h) i) h)) := rfl

theorem carpet_succ_hit {n : ℕ} {V : Window} {c : ℝ} {h : Fld V} {O : Set ℂ} (hO : IsOpen O) {A : Layer}
    (hA : twoValued V c (2 * heightGap) (2 * heightGap) h = A) :
    (fullCarpet (n + 1) V c h ∩ O).Nonempty ↔ (A.trace ∩ O).Nonempty ∨
      ∃ i, CellIndex V A i ∧ (fullCarpet n (cell V A i) (A.label i) (restrictField (cell V A i) h) ∩ O).Nonempty := by
  rw [fullCarpet_succ, hA, closure_inter_open_nonempty_iff hO]
  constructor
  · rintro ⟨z, hz | hz, hzO⟩
    · exact Or.inl ⟨z, hz, hzO⟩
    · simp only [mem_iUnion] at hz
      obtain ⟨i, hi, hz⟩ := hz
      exact Or.inr ⟨i, hi, z, hz, hzO⟩
  · rintro (⟨z, hz, hzO⟩ | ⟨i, hi, z, hz, hzO⟩)
    · exact ⟨z, Or.inl hz, hzO⟩
    · exact ⟨z, Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hz⟩⟩), hzO⟩

/-- **The carpets are measurable.** -/
theorem meas_carpet (hF : TwoValuedFamilySpec twoValuedFamily) (U : Window) {O : Set ℂ} (hO : IsOpen O) (n : ℕ) :
    MeasurableSet {p : Window × ℝ × Fld U | p.1 ≤ U ∧
      (fullCarpet n p.1 p.2.1 (restrictField p.1 p.2.2) ∩ O).Nonempty} := by
  have hle : MeasurableSet {p : Window × ℝ × Fld U | p.1 ≤ U} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window U)
  induction n with
  | zero =>
    have h1 : MeasurableSet {V : Window | (frontier (points V) ∩ O).Nonempty} := by
      simp only [frontier_hit hO, ofPred_exists]
      refine MeasurableSet.iUnion fun i => ?_
      by_cases h : qBall i ⊆ O
      · simp only [h, true_and]
        exact (meas_hit_window isOpen_ball).inter (meas_miss_window isOpen_ball)
      · simp [h]
    exact hle.inter (measurable_fst h1)
  | succ n ih =>
    have hL := measurable_firstLayer hF U
    have hVL : Measurable fun p : Window × ℝ × Fld U => (p.1, firstLayer U p) := measurable_fst.prodMk hL
    have hm : ∀ i : ℕ, Measurable fun p : Window × ℝ × Fld U =>
        ((cell p.1 (firstLayer U p) i, (firstLayer U p).label i, p.2.2) : Window × ℝ × Fld U) := fun i =>
      ((measurable_cell i).comp hVL).prodMk (((measurable_label_apply i).comp hL).prodMk
        (measurable_snd.comp measurable_snd))
    have hs := hle.inter ((hL (measurable_layer_hit hO)).union (MeasurableSet.iUnion fun i =>
      (hVL (measurableSet_cellIndex i)).inter (hm i ih)))
    convert hs using 1
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rcases (carpet_succ_hit hO (firstLayer_of_le h1).symm).1 h2 with h3 | ⟨i, h3, h4⟩
      · exact Or.inl h3
      · refine Or.inr (mem_iUnion.2 ⟨i, h3, (cell_le' _ _ _).trans h1, ?_⟩)
        rwa [restrict_restrict h1 (cell_le' _ _ _)] at h4
    · rintro ⟨h1, h2⟩
      refine ⟨h1, (carpet_succ_hit hO (firstLayer_of_le h1).symm).2 ?_⟩
      rcases h2 with h3 | h3
      · exact Or.inl h3
      · obtain ⟨i, h3, -, h4⟩ := mem_iUnion.1 h3
        refine Or.inr ⟨i, h3, ?_⟩
        rwa [restrict_restrict h1 (cell_le' _ _ _)]

theorem meas_carpet_at (hF : TwoValuedFamilySpec twoValuedFamily) (U : Window) (c : ℝ) {O : Set ℂ} (hO : IsOpen O)
    (n : ℕ) : MeasurableSet {h : Fld U | (fullCarpet n U c h ∩ O).Nonempty} := by
  have h1 : Measurable fun h : Fld U => ((U, c, h) : Window × ℝ × Fld U) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h2 := h1 (meas_carpet hF U hO n)
  convert h2 using 1
  ext h
  show _ ↔ U ≤ U ∧ (fullCarpet n U c (restrictField U h) ∩ O).Nonempty
  rw [restrict_self]
  exact (and_iff_right le_rfl).symm

end CriticalFK.P202
