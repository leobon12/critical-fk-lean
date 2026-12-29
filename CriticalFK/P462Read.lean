import CriticalFK.P462Chart
import CriticalFK.P462Lem
import IGBlueprint.Lib.N53_1FinRMea
import MoT.S05M2A

/-! P462, 8: contacts, charts and the path in slow time are measurable, on a space of good samples. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

variable {Ω : Type} [MeasurableSpace Ω] {H : Ω → HField}

/-- A measurable family of good samples. -/
structure Rd (H : Ω → HField) : Prop where
  ok : ∀ ω, Ok (H ω)
  enter : ∀ ω n, S10.CellIndex dWin (loopLayer (H ω)) n → ∀ u, trunkAt (H ω) u ∉ filling (H ω) n
  trunk : ∀ u, Measurable fun ω => trunkAt (H ω) u
  layer : Measurable fun ω => loopLayer (H ω)

theorem Rd.index (R : Rd H) (n : ℕ) : MeasurableSet {ω | S10.CellIndex dWin (loopLayer (H ω)) n} :=
  (measurable_const.prodMk R.layer : Measurable fun ω => (dWin, loopLayer (H ω))) (P202.measurableSet_cellIndex n)

theorem dWin_points : points dWin = IGBlueprint.D := Metric.isOpen_ball.interior_eq

theorem cell_D {h : HField} {n : ℕ} : points (S10.cell dWin (loopLayer h) n) ⊆ IGBlueprint.D := fun w hw => by
  have h2 : w ∈ points dWin := P202.cell_le' dWin (loopLayer h) n hw
  rwa [dWin_points] at h2

theorem toHalf_ne {w : ℂ} (hw : w ∈ IGBlueprint.D) : toHalf w + 2 * Complex.I ≠ 0 := by
  have h1 := ne_one hw
  intro k
  unfold toHalf at k
  have h2 : 2 * Complex.I * (1 + w) + 2 * Complex.I * (1 - w) = 0 := by
    have := congrArg (· * (1 - w)) k
    simp only [add_mul, div_mul_cancel₀ _ h1, zero_mul] at this
    exact this
  have : (4 : ℂ) * Complex.I = 0 := by linear_combination h2
  simp at this

/-- The chart of the half-plane, the inverse of `toHalf`. -/
def toDisk (z : ℂ) : ℂ := (z - 2 * Complex.I) / (z + 2 * Complex.I)

theorem toDisk_toHalf {w : ℂ} (hw : w ∈ IGBlueprint.D) : toDisk (toHalf w) = w := by
  have h1 := ne_one hw
  have h2 := toHalf_ne hw
  unfold toDisk
  rw [div_eq_iff h2]
  unfold toHalf
  field_simp
  ring

theorem mem_filling {h : HField} {n : ℕ} {z : ℂ} : z ∈ filling h n ↔
    z + 2 * Complex.I ≠ 0 ∧ toDisk z ∈ points (S10.cell dWin (loopLayer h) n) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨toHalf_ne (cell_D hw), by rwa [toDisk_toHalf (cell_D hw)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, toHalf_inv h1⟩

theorem open_filling {h : HField} (H : Ok h) (n : ℕ) : IsOpen (filling h n) := by
  by_cases hn : S10.CellIndex dWin (loopLayer h) n
  · exact filling_open H hn
  · unfold filling
    rw [P202.cell_of_not hn]
    simp [points]

theorem cell_meas {V : Window} {A : Ω → S10.Layer} (hA : Measurable A) (n : ℕ) :
    Measurable fun ω => S10.cell V (A ω) n := by
  have h1 : Measurable fun ω => ((V, A ω) : Window × S10.Layer) := measurable_const.prodMk hA
  exact (P202.measurable_cell n).comp h1

theorem Rd.window (R : Rd H) (n : ℕ) : Measurable fun ω => win (filling (H ω) n) := by
  refine Lib.N53_1Fin.meas_window fun C hC => ?_
  have e0 : ∀ ω, points (win (filling (H ω) n)) = filling (H ω) n := fun ω => (open_filling (R.ok ω) n).interior_eq
  simp only [e0]
  by_cases h0 : ∀ z ∈ C, z + 2 * Complex.I ≠ 0
  · have hK : IsCompact (toDisk '' C) := by
      refine hC.image_of_continuousOn ?_
      unfold toDisk
      exact ContinuousOn.div (by fun_prop) (by fun_prop) h0
    have e : {ω | C ⊆ filling (H ω) n} = {ω | toDisk '' C ⊆ points (S10.cell dWin (loopLayer (H ω)) n)} := by
      ext ω
      simp only [mem_ofPred_eq, image_subset_iff]
      exact ⟨fun k z hz => (mem_filling.1 (k hz)).2, fun k z hz => mem_filling.2 ⟨h0 z hz, k hz⟩⟩
    rw [e]
    have hm : Measurable fun ω => S10.cell dWin (loopLayer (H ω)) n := cell_meas R.layer n
    have h2 := MeasurableSet.preimage (MoT.S05M2.meas_sub hK) hm
    refine (congrArg MeasurableSet ?_).mp h2
    ext ω
    simp only [mem_preimage, mem_ofPred_eq]
  · push Not at h0
    obtain ⟨z, hz, k⟩ := h0
    have e : {ω | C ⊆ filling (H ω) n} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => (mem_filling.1 (h hz)).1 k
    rw [e]; exact MeasurableSet.empty

theorem Rd.mem (R : Rd H) (n : ℕ) (z : ℂ) : MeasurableSet {ω | z ∈ filling (H ω) n} := by
  have h := R.window n (MoT.S05M2.meas_sub (isCompact_singleton (x := z)))
  refine (congrArg MeasurableSet ?_).mp h
  ext ω
  show {z} ⊆ points (win (filling (H ω) n)) ↔ _
  rw [singleton_subset_iff, show points (win (filling (H ω) n)) = filling (H ω) n from (open_filling (R.ok ω) n).interior_eq]
  rfl

/-! ## Contacts -/

/-- The distance of the trunk to a filling. -/
def gap (h : HField) (n : ℕ) (u : ℝ≥0) : ℝ :=
  if S10.CellIndex dWin (loopLayer h) n then Metric.infDist (trunkAt h u) (filling h n) else 1

theorem gap_zero {h : HField} {n : ℕ} (O : S10.CellIndex dWin (loopLayer h) n → ∀ u, trunkAt h u ∉ filling h n) {u : ℝ≥0} :
    gap h n u = 0 ↔ S10.CellIndex dWin (loopLayer h) n ∧ trunkAt h u ∈ ring h n := by
  unfold gap
  by_cases hn : S10.CellIndex dWin (loopLayer h) n
  · have hne : (filling h n).Nonempty := ⟨_, mem_image_of_mem _ (index_mem hn)⟩
    rw [ite_eq_left hn, ← Metric.mem_closure_iff_infDist_zero hne]
    refine ⟨fun k => ⟨hn, k, fun k' => O hn u (interior_subset k')⟩, fun k => k.2.1⟩
  · rw [ite_eq_right hn]; simp [hn]

theorem Rd.gap_meas (R : Rd H) (n : ℕ) (u : ℝ≥0) : Measurable fun ω => gap (H ω) n u := by
  refine measurable_of_Iio fun ε => ?_
  have e : (fun ω => gap (H ω) n u) ⁻¹' Iio ε = ({ω | S10.CellIndex dWin (loopLayer (H ω)) n} ∩
      ⋃ i : ℕ, {ω | S10.rationalPoint i ∈ filling (H ω) n} ∩ {ω | dist (trunkAt (H ω) u) (S10.rationalPoint i) < ε}) ∪
      ({ω | S10.CellIndex dWin (loopLayer (H ω)) n}ᶜ ∩ {_ω | (1 : ℝ) < ε}) := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_compl_iff]
    unfold gap
    by_cases hn : S10.CellIndex dWin (loopLayer (H ω)) n
    · have hne : (filling (H ω) n).Nonempty := ⟨_, mem_image_of_mem _ (index_mem hn)⟩
      simp only [hn, ite_true, true_and, not_true, false_and, or_false]
      rw [Metric.infDist_lt_iff hne]
      constructor
      · rintro ⟨y, hy, hd⟩
        have hO : IsOpen (filling (H ω) n ∩ {y | dist (trunkAt (H ω) u) y < ε}) :=
          (open_filling (R.ok ω) n).inter (isOpen_lt (by fun_prop) continuous_const)
        obtain ⟨z, hz, i, rfl⟩ := P202.denseRange_rationalPoint.inter_open_nonempty _ hO ⟨y, hy, hd⟩
        exact ⟨i, hz.1, hz.2⟩
      · rintro ⟨i, h1, h2⟩; exact ⟨_, h1, h2⟩
    · simp [hn]
  rw [e]
  refine ((R.index n).inter (MeasurableSet.iUnion fun i => (R.mem n _).inter ?_)).union
    ((R.index n).compl.inter (MeasurableSet.const _))
  exact measurableSet_lt ((R.trunk u).dist measurable_const) measurable_const

theorem Rd.early (R : Rd H) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet {ω | S10.CellIndex dWin (loopLayer (H ω)) n ∧ ∃ u ≤ t, trunkAt (H ω) u ∈ ring (H ω) n} := by
  have h := meas_zero (X := fun ω u => gap (H ω) n u) (fun ω => ?_) (fun ω u => ?_) (R.gap_meas n) t
  · refine (congrArg MeasurableSet ?_).mp h
    ext ω
    simp only [mem_ofPred_eq, gap_zero (R.enter ω n)]
    exact ⟨fun ⟨u, h1, h2, h3⟩ => ⟨h2, u, h1, h3⟩, fun ⟨h2, u, h1, h3⟩ => ⟨u, h1, h2, h3⟩⟩
  · unfold gap
    split_ifs
    · exact (Metric.continuous_infDist_pt _).comp (R.ok ω).trunk
    · exact continuous_const
  · unfold gap; split_ifs
    · exact Metric.infDist_nonneg
    · exact zero_le_one

theorem Rd.met (R : Rd H) (n : ℕ) : MeasurableSet {ω | Met (H ω) n} := by
  have e : {ω | Met (H ω) n} = ⋃ N : ℕ, {ω | S10.CellIndex dWin (loopLayer (H ω)) n ∧
      ∃ u ≤ (N : ℝ≥0), trunkAt (H ω) u ∈ ring (H ω) n} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, u, hu⟩
      obtain ⟨N, hN⟩ := exists_nat_ge u
      exact ⟨N, h1, u, hN, hu⟩
    · rintro ⟨N, h1, u, -, hu⟩; exact ⟨h1, u, hu⟩
  rw [e]; exact MeasurableSet.iUnion fun N => R.early n N

theorem ring_empty {h : HField} {n : ℕ} (hn : ¬ S10.CellIndex dWin (loopLayer h) n) : ring h n = ∅ := by
  unfold ring filling
  rw [P202.cell_of_not hn]
  simp [points]

theorem Rd.contact (R : Rd H) (n : ℕ) : Measurable fun ω => contact (H ω) n := by
  refine measurable_of_Iic fun t => ?_
  have e : (fun ω => S44.contact (H ω) n) ⁻¹' Iic t = {ω | S10.CellIndex dWin (loopLayer (H ω)) n ∧
      ∃ u ≤ t, trunkAt (H ω) u ∈ ring (H ω) n} ∪ {ω | Met (H ω) n}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_compl_iff]
    by_cases hn : Met (H ω) n
    · simp only [hn, not_true, or_false]
      exact ⟨fun k => ⟨hn.1, _, k, ((R.ok ω).loop n hn).2.1⟩, fun ⟨_, u, h1, h2⟩ =>
        (show S44.contact (H ω) n ≤ u from csInf_le (OrderBot.bddBelow _) h2).trans h1⟩
    · have h0 : {u | trunkAt (H ω) u ∈ ring (H ω) n} = ∅ := by
        by_cases hi : S10.CellIndex dWin (loopLayer (H ω)) n
        · refine eq_empty_of_forall_notMem fun u hu => hn ⟨hi, u, hu⟩
        · rw [ring_empty hi]; rfl
      simp only [hn, not_false_iff, or_true, iff_true]
      unfold S44.contact
      rw [h0, NNReal.sInf_empty]; exact bot_le
  rw [e]
  exact (R.early n t).union (R.met n).compl

/-! ## Slow time at random times -/

theorem Rd.after (R : Rd H) {u : Ω → ℝ≥0} (hu : Measurable u) : Measurable fun ω => slowAfter (H ω) (u ω) := by
  unfold slowAfter
  refine (measurable_coe_nnreal_real.comp hu).add (Measurable.tsum fun n => ?_)
  have h1 : MeasurableSet {ω | S44.contact (H ω) n ≤ u ω} := measurableSet_le (R.contact n) hu
  exact Measurable.ite ((R.met n).inter h1) measurable_const measurable_const

theorem Rd.before (R : Rd H) {u : Ω → ℝ≥0} (hu : Measurable u) : Measurable fun ω => slowBefore (H ω) (u ω) := by
  unfold slowBefore
  refine (measurable_coe_nnreal_real.comp hu).add (Measurable.tsum fun n => ?_)
  have h1 : MeasurableSet {ω | S44.contact (H ω) n < u ω} := measurableSet_lt (R.contact n) hu
  exact Measurable.ite ((R.met n).inter h1) measurable_const measurable_const

theorem Rd.st (R : Rd H) {r : Ω → ℝ≥0} (hr : Measurable r) : Measurable fun ω => slowTrunk (H ω) (r ω) := by
  refine measurable_of_Iic fun v => ?_
  have e : (fun ω => slowTrunk (H ω) (r ω)) ⁻¹' Iic v = {ω | (r ω : ℝ) ≤ slowAfter (H ω) v} := by
    ext ω; exact st_le
  rw [e]
  exact measurableSet_le (measurable_coe_nnreal_real.comp hr) (R.after measurable_const)

theorem Rd.trunk_at (R : Rd H) {u : Ω → ℝ≥0} (hu : Measurable u) : Measurable fun ω => trunkAt (H ω) (u ω) :=
  meas_at (X := fun ω u => trunkAt (H ω) u) (fun ω => (R.ok ω).trunk) R.trunk hu

end CriticalFK.P462
