import CriticalFK.P214Event
import CriticalFK.P214Bound
import CriticalFK.P214Mesh
import CriticalFK.P214Area
import CriticalFK.P214

/-! P214: the three statements. `L6_8_mesh` from U6.1a, U6.2a, the terminal clause of D6.6, L6.5 and E6.2. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

/-- Two points of the countable dense set at distance larger than `r`. -/
def big (r : ℝ) (V : Window) : Prop :=
  ∃ i j : ℕ, rationalPoint i ∈ points V ∧ rationalPoint j ∈ points V ∧ r < dist (rationalPoint i) (rationalPoint j)

theorem measurableSet_big (r : ℝ) : MeasurableSet {V : Window | big r V} := by
  have hm : ∀ i, MeasurableSet {V : Window | rationalPoint i ∈ points V} := fun i =>
    (Measurable.prodMk (f := fun V : Window => V) (g := fun _ : Window => rationalPoint i) measurable_id
      measurable_const) MoT.S05M2.meas_mem
  have e : {V : Window | big r V} = ⋃ i, ⋃ j, ({V : Window | rationalPoint i ∈ points V} ∩
      ({V : Window | rationalPoint j ∈ points V} ∩ {_V | r < dist (rationalPoint i) (rationalPoint j)})) := by
    ext V; simp only [mem_iUnion]; rfl
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => (hm i).inter ((hm j).inter (MeasurableSet.const _))

theorem big_of_diam {V : Window} {r : ℝ} (hr : 0 ≤ r) (h : r < Metric.diam (points V)) : big r V := by
  obtain ⟨z, hz, w, hw, hzw⟩ : ∃ z ∈ points V, ∃ w ∈ points V, r < dist z w := by
    by_contra! hn
    exact absurd (Metric.diam_le_of_forall_dist_le hr hn) (not_le.2 h)
  have hO : IsOpen {p : ℂ × ℂ | p.1 ∈ points V ∧ p.2 ∈ points V ∧ r < dist p.1 p.2} :=
    (V.isOpen.preimage continuous_fst).inter ((V.isOpen.preimage continuous_snd).inter
      (isOpen_lt continuous_const (continuous_fst.dist continuous_snd)))
  obtain ⟨⟨i, j⟩, h1, h2, h3⟩ := (P202.denseRange_rationalPoint.prodMap P202.denseRange_rationalPoint).exists_mem_open
    hO ⟨(z, w), hz, hw, hzw⟩
  exact ⟨i, j, h1, h2, h3⟩

theorem diam_of_big {V : Window} {r : ℝ} (hb : Bornology.IsBounded (points V)) (h : big r V) :
    r < Metric.diam (points V) := by
  obtain ⟨i, j, h1, h2, h3⟩ := h
  exact h3.trans_le (Metric.dist_le_diam_of_mem hb h1 h2)

/-- A layer with a large cell. -/
def bigZ (r : ℝ) : Set (Window × Layer) := {p | ∃ i, CellIndex p.1 p.2 i ∧ big r (cell p.1 p.2 i)}

/-- A layer with infinitely many cells which are not small. -/
def infZ : Set (Window × Layer) :=
  {p | ∃ j : ℕ, ∀ N : ℕ, ∃ i ≥ N, CellIndex p.1 p.2 i ∧ big (1 / ((j : ℝ) + 1)) (cell p.1 p.2 i)}

theorem meas_bigCell (r : ℝ) (i : ℕ) :
    MeasurableSet {p : Window × Layer | CellIndex p.1 p.2 i ∧ big r (cell p.1 p.2 i)} :=
  (P202.measurableSet_cellIndex i).inter (P202.measurable_cell i (measurableSet_big r))

theorem meas_bigZ (r : ℝ) : MeasurableSet (bigZ r) := by
  have e : bigZ r = ⋃ i, {p : Window × Layer | CellIndex p.1 p.2 i ∧ big r (cell p.1 p.2 i)} := by
    ext p; simp only [mem_iUnion]; rfl
  rw [e]; exact MeasurableSet.iUnion fun i => meas_bigCell r i

theorem meas_infZ : MeasurableSet infZ := by
  have e : infZ = ⋃ j : ℕ, ⋂ N : ℕ, ⋃ i : ℕ, ⋃ (_ : i ≥ N),
      {p : Window × Layer | CellIndex p.1 p.2 i ∧ big (1 / ((j : ℝ) + 1)) (cell p.1 p.2 i)} := by
    ext p; simp only [mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨j, h⟩; exact ⟨j, fun N => let ⟨i, h1, h2⟩ := h N; ⟨i, h1, h2⟩⟩
    · rintro ⟨j, h⟩; exact ⟨j, fun N => let ⟨i, h1, h2⟩ := h N; ⟨i, h1, h2⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun N => MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => meas_bigCell _ i

/-- **Large children in the depth `j + 1`**: the bound halves with every pair. -/
theorem big_pairs (h1 : U6_1a) (h2 : L6_5_identification) (c r : ℝ) {K : ℝ≥0∞}
    (hK : ∀ U : Window, IsJordanWindow U → ∀ m : ℝ,
      (gffLaw U fun _ => m * heightGap) (ev (bigZ r) c 0 U m) ≤ K * volume (points U)) (j : ℕ) :
    (∀ F : Window, IsJordanWindow F →
      (gffLaw F fun _ => c * heightGap) (ev (bigZ r) c j F c) ≤ K * (1 / 2) ^ (j / 2) * volume (points F)) ∧
    (∀ F : Window, IsJordanWindow F →
      (gffLaw F fun _ => (c + 1) * heightGap) (ev (bigZ r) c j F (c + 1)) ≤
        K * (1 / 2) ^ ((j + 1) / 2) * volume (points F)) ∧
    (∀ F : Window, IsJordanWindow F →
      (gffLaw F fun _ => (c - 1) * heightGap) (ev (bigZ r) c j F (c - 1)) ≤
        K * (1 / 2) ^ ((j + 1) / 2) * volume (points F)) := by
  induction j with
  | zero =>
    refine ⟨fun F hF => ?_, fun F hF => ?_, fun F hF => ?_⟩ <;>
    · simpa using hK F hF _
  | succ j ih =>
    obtain ⟨i0, ip, im⟩ := ih
    have hZ := meas_bigZ r
    have hpow : (1 / 2 : ℝ≥0∞) ^ ((j + 1 + 1) / 2) = 1 / 2 * (1 / 2) ^ (j / 2) := by
      rw [show (j + 1 + 1) / 2 = j / 2 + 1 by omega, pow_succ']
    refine ⟨fun F hF => ?_, fun F hF => ?_, fun F hF => ?_⟩
    · refine (ev_step h1 h2 hZ c j (fun G hG _ => ip G hG) (fun G hG _ => im G hG) hF).trans (le_of_eq ?_)
      rw [← add_mul, ENNReal.add_halves, one_mul]
    · refine (ev_step h1 h2 hZ c j (p := 0) (q := K * (1 / 2) ^ (j / 2)) (fun G _ ho => ?_) (fun G hG _ => ?_) hF).trans
        (le_of_eq ?_)
      · exact absurd (by ring) ((ok_iff c _).1 ho).2
      · rw [show c + 1 - 1 = c by ring]; exact i0 G hG
      · rw [hpow]; ring
    · refine (ev_step h1 h2 hZ c j (p := K * (1 / 2) ^ (j / 2)) (q := 0) (fun G hG _ => ?_) (fun G _ ho => ?_) hF).trans
        (le_of_eq ?_)
      · rw [show c - 1 + 1 = c by ring]; exact i0 G hG
      · exact absurd (by ring) ((ok_iff c _).1 ho).1
      · rw [hpow]; ring

/-- Almost surely no live node has infinitely many children which are not small. -/
theorem inf_null (h1 : U6_1a) (h2 : L6_5_identification) (h3 : L6_5_crosscuts) (c : ℝ) (n : ℕ) :
    ∀ m : ℝ, ∀ F : Window, IsJordanWindow F → (gffLaw F fun _ => m * heightGap) (ev infZ c n F m) = 0 := by
  induction n with
  | zero =>
    intro m F hF
    rw [ev_zero, measure_eq_zero_iff_ae_notMem]
    filter_upwards [null_children h3 h2 hF m] with h hh
    rintro ⟨j, hj⟩
    have hfin := hh (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := hfin.bddAbove
    obtain ⟨i, hi, hI, hb⟩ := hj (N + 1)
    have hbd : Bornology.IsBounded (points (cell F (halfLayer F m h) i)) := hF.2.subset (P202.cell_le' F _ i)
    have := hN ⟨hI, by rw [Metric.diam_closure]; exact (diam_of_big hbd hb).le⟩
    exact absurd (hi.trans this) (by simp)
  | succ n ih =>
    intro m F hF
    refine le_antisymm ((ev_step h1 h2 meas_infZ c n (p := 0) (q := 0) (fun G hG _ => ?_) (fun G hG _ => ?_) hF).trans
      (le_of_eq (by simp))) bot_le
    · rw [ih _ G hG]; exact bot_le
    · rw [ih _ G hG]; exact bot_le

/-- **L6.8, the geometric step.** Used: all of U6.1a except the CLE clauses; of U6.2a the closure identity; of
D6.6 the terminal clause; of L6.5 the null family of the crosscuts, the fan trace, and the Jordan cells. -/
theorem L6_8_mesh_of (h1 : S10.U6_1a) (h2 : S10.U6_2a) (h3 : S10.L6_5_crosscuts) (h4 : S10.L6_5_identification)
    (h5 : S10.D6_6_kernel) (h6 : S10.E6_2) : S10.L6_8_mesh := by
  rw [L6_8_mesh_iff_ordinary]
  intro U hU c
  have hreach := ae_reachesOriginalChildren h2 h5 (U6_2f_of h1) U hU c _ Measure.AbsolutelyContinuous.rfl
  have : IsProbabilityMeasure (gffLaw U fun _ => c * heightGap) :=
    P202.isProbability_gff (P202.admissible_of_dirichlet (dirichlet_of_jordan hU).1) _
  -- the mesh
  have hmesh : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), UniformActiveMesh U c h := by
    refine ae_uniformActiveMesh_of_summable U c _ fun j => ?_
    obtain ⟨A, hA, hb⟩ := window_bound h1 h6
    set r : ℝ := 1 / ((j : ℝ) + 1) / 2 with hr
    have hr0 : 0 < r := by positivity
    set K : ℝ≥0∞ := ENNReal.ofReal A / ENNReal.ofReal (r ^ 2)
    have hKt : K ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hK : ∀ V : Window, IsJordanWindow V → ∀ m : ℝ,
        (gffLaw V fun _ => m * heightGap) (ev (bigZ r) c 0 V m) ≤ K * volume (points V) := by
      intro V hV m
      refine (measure_mono fun h hh => ?_).trans (hb V hV m r hr0)
      rw [ev_zero] at hh
      obtain ⟨i, hi, hB⟩ := hh
      exact ⟨i, hi, by rw [Metric.diam_closure]; exact diam_of_big (hV.2.subset (P202.cell_le' V _ i)) hB⟩
    have hsub : ∀ n, badActiveMesh U c (1 / ((j : ℝ) + 1)) (n + 1) ⊆ ev (bigZ r) c n U c := by
      rintro n h ⟨a, ha, hp, -, hd⟩
      cases a using List.reverseRecOn with
      | nil => simp at ha
      | append_singleton a i =>
        rw [sweepNode_append_singleton] at hp hd
        have hI : (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true ∧
          CellIndex (sweepNode U c h a).domain (lay (sweepNode U c h a)) i := of_decide_eq_true hp
        refine ⟨a, by simpa using ha, ⟨hI.1, hI.2.1⟩, i, hI.2.2, big_of_diam hr0.le ?_⟩
        rw [Metric.diam_closure] at hd
        have : r < 1 / ((j : ℝ) + 1) := half_lt_self (by positivity)
        exact this.trans_le hd
    have hvol : volume (points U) ≠ (∞ : ℝ≥0∞) := hU.2.measure_lt_top.ne
    have htail : (∑' n : ℕ, (gffLaw U fun _ => c * heightGap)
        (badActiveMesh U c (1 / ((j : ℝ) + 1)) (n + 1))) ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKt (show (4 : ℝ≥0∞) ≠ ∞ by norm_num)) hvol) ?_
      calc _ ≤ ∑' n : ℕ, K * (1 / 2) ^ (n / 2) * volume (points U) :=
            ENNReal.tsum_le_tsum fun n => (measure_mono (hsub n)).trans ((big_pairs h1 h4 c r hK n).1 U hU)
        _ = K * 4 * volume (points U) := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, tsum_half_power]
    rw [tsum_eq_zero_add' ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, htail⟩
  -- the null families
  have hnull : ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n : ℕ, h ∉ ev infZ c n U c :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (inf_null h1 h4 h3 c n c U hU)
  filter_upwards [hmesh, hnull, hreach] with h hm hn hr
  refine ⟨hm, stageNullFamily_of_children U hU.2 c h fun a hp ha ε hε => ?_, hr⟩
  by_contra hinf
  refine hn a.length ⟨a, rfl, ⟨hp, ha⟩, ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨j, fun N => ?_⟩
  obtain ⟨i, hi, hN⟩ := Set.Infinite.exists_gt hinf N
  rw [mem_ofPred_eq, sweepNode_append_singleton] at hi
  have hI : (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true ∧
    CellIndex (sweepNode U c h a).domain (lay (sweepNode U c h a)) i := of_decide_eq_true hi.1
  have hd := hi.2
  rw [Metric.diam_closure] at hd
  exact ⟨i, hN.le, hI.2.2, big_of_diam (by positivity) (hj.trans_le hd)⟩

/-- The local-set input named in `P214Literature`, proved. -/
theorem pairedSurvival_of (h1 : S10.U6_1a) : PairedSurvival := U6_2f_iff_pairedSurvival.1 (U6_2f_of h1)

end CriticalFK.P214

#print axioms CriticalFK.P214.L6_8_mesh_of
#print axioms CriticalFK.P214.pairedSurvival_of
#check @CriticalFK.P214.U6_2f_of
#check @CriticalFK.P214.L6_8_of
