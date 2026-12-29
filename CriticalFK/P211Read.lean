import CriticalFK.P209Pick
import CriticalFK.P209Markov
import CriticalFK.P212Returns
import IGBlueprint.Lib.N79_1RulRaiRed

/-! P211: the constant mean of the free field is read off the field, by tests of small variance. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical NNReal
namespace CriticalFK.P211
open S10

def lt (i : ℕ) : PlaneTest := P209.fam ((exists_surjective_nat (List P209.BumpData)).choose i)

theorem lt_surj (l : List P209.BumpData) : ∃ i, lt i = P209.fam l := by
  obtain ⟨i, hi⟩ := (exists_surjective_nat (List P209.BumpData)).choose_spec l
  exact ⟨i, by unfold lt; rw [hi]⟩

/-- A test with small variance in the window. -/
def Lw (D : Window) (n i : ℕ) : Prop := tsupport (lt i : ℂ → ℝ) ⊆ points D ∧ mass (lt i) = 1 ∧
  greenCov (points D) (lt i) (lt i) ≤ (1 / 4) ^ n

def Fst (D : Window) (n i : ℕ) : Prop := Lw D n i ∧ ∀ j < i, ¬ Lw D n j

/-- There is a test of small variance in every bounded domain. -/
theorem exists_lw {D : Window} (hb : Bornology.IsBounded (points D)) (hn : (points D).Nonempty)
    (hc : IsPreconnected (points D)) (hD : ZBAdmissible D) (n : ℕ) : ∃ i, Lw D n i := by
  obtain ⟨z, hz, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hn.closure Complex.continuous_re.continuousOn
  have hle : ∀ w ∈ points D, w.re ≤ z.re := fun w hw => hmax (subset_closure hw)
  have hzD : z ∉ points D := fun h => by
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 D.isOpen z h
    have h1 : z + ((ε / 2 : ℝ) : ℂ) ∈ points D := hs (by
      rw [mem_ball, dist_eq_norm]; simp [abs_of_pos hε]; linarith)
    have := hle _ h1
    simp at this; linarith
  obtain ⟨w₀, hw₀⟩ := hn
  set b : ℝ := ‖w₀ - z‖ with hbdef
  have hb0 : 0 < b := norm_pos_iff.2 (sub_ne_zero.2 fun h => hzD (h ▸ hw₀))
  have hhit : ∀ s ∈ Ioo 0 b, ∃ w ∈ points D, ‖w - z‖ = s := fun s hs => by
    obtain ⟨w₁, hw₁, hd⟩ := Metric.mem_closure_iff.1 hz s hs.1
    have h1 := hc.intermediate_value hw₁ hw₀ (f := fun w => ‖w - z‖)
      (continuous_id.sub continuous_const).norm.continuousOn
    exact h1 ⟨by rw [dist_comm, dist_eq_norm] at hd; exact hd.le, hs.2.le⟩
  set K : ℝ := P209.lowK / (1 / 4) ^ n with hK
  have hK0 : 0 < K := div_pos P209.lowK_pos (by positivity)
  set a : ℝ := b * Real.exp (-K) with ha
  have ha0 : 0 < a := by positivity
  have hab : a < b := by
    have : Real.exp (-K) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    nlinarith
  obtain ⟨l, h1, h2, h3⟩ := P209.exists_low D.isOpen (z := z) ha0 hab fun s hs => hhit s ⟨ha0.trans hs.1, hs.2⟩
  obtain ⟨i, hi⟩ := lt_surj l
  refine ⟨i, by rw [hi]; exact h2, by rw [hi]; exact h1, ?_⟩
  rw [hi]
  have h4 := h3 D hD h2 fun r hr => ⟨z + ((r : ℝ) : ℂ), by
    rw [mem_sphere, dist_eq_norm]; simp [abs_of_pos (ha0.trans hr.1)], fun h => by
      have := hle _ h
      have h5 := ha0.trans hr.1
      simp at this; linarith⟩
  have h5 : Real.log (b / a) = K := by
    rw [ha, show b / (b * Real.exp (-K)) = Real.exp K by rw [Real.exp_neg]; field_simp, Real.log_exp]
  rw [h5] at h4
  refine h4.trans (le_of_eq ?_)
  rw [hK]
  have := P209.lowK_pos.ne'
  field_simp

theorem exists_fst {D : Window} (hb : Bornology.IsBounded (points D)) (hn : (points D).Nonempty)
    (hc : IsPreconnected (points D)) (hD : ZBAdmissible D) (n : ℕ) : ∃ i, Fst D n i :=
  ⟨Nat.find (exists_lw hb hn hc hD n), Nat.find_spec (exists_lw hb hn hc hD n),
    fun _ hj => Nat.find_min (exists_lw hb hn hc hD n) hj⟩

/-- The value of a field on a plane test. -/
def ev (D : Window) (φ : PlaneTest) (k : Fld D) : ℝ :=
  if h : tsupport (φ : ℂ → ℝ) ⊆ points D then k (P209.testIn D φ h) else 0

theorem ev_restrict {D V : Window} (hDV : D ≤ V) {φ : PlaneTest} (h : tsupport (φ : ℂ → ℝ) ⊆ points D)
    (k : Fld V) : ev D φ (restrictField D k) = ev V φ k := by
  unfold ev
  have h' : tsupport (φ : ℂ → ℝ) ⊆ points V := h.trans hDV
  rw [dite_eq_left h, dite_eq_left h', Lib.N2_3R.restrictField_apply hDV]
  congr 1
  ext z
  rw [Lib.N21_2.asTest_apply_of_le hDV]
  rfl

theorem measurable_ev (D : Window) (φ : PlaneTest) : Measurable (ev D φ) := by
  unfold ev
  split_ifs with h
  · exact measurable_distOn_apply _
  · exact measurable_const

theorem ev_shift {D : Window} {φ : PlaneTest} (h : tsupport (φ : ℂ → ℝ) ⊆ points D) (hm : mass φ = 1)
    (k : Fld D) (s : ℝ) : ev D φ (shift k s) = ev D φ k + s := by
  unfold ev
  rw [dite_eq_left h, dite_eq_left h, Lib.N25_2Pin.shift_apply]
  have : mass (P209.testIn D φ h) = 1 := hm
  rw [this, mul_one]

/-- The mean `m` is read off the field `k`. -/
def Reads (D : Window) (m : ℝ) (k : Fld D) : Prop :=
  ∀ j : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ i, Fst D n i → |ev D (lt i) k - m| ≤ 1 / ((j : ℝ) + 1)

/-- The mean is determined. -/
theorem reads_unique {D : Window} (hb : Bornology.IsBounded (points D)) (hn : (points D).Nonempty)
    (hc : IsPreconnected (points D)) (hD : ZBAdmissible D) {m m' s : ℝ} {k : Fld D} (h : Reads D m k)
    (h' : Reads D m' (shift k s)) : m' = m + s := by
  by_contra hne
  have hd : 0 < |m' - (m + s)| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hd)
  obtain ⟨M, hM⟩ := h j
  obtain ⟨M', hM'⟩ := h' j
  obtain ⟨i, hi⟩ := exists_fst hb hn hc hD (max M M')
  have h1 := hM _ (le_max_left _ _) i hi
  have h2 := hM' _ (le_max_right _ _) i hi
  rw [ev_shift hi.1.1 hi.1.2.1] at h2
  have h3 := abs_sub_le m' (ev D (lt i) k + s) (m + s)
  rw [abs_sub_comm m' (ev D (lt i) k + s)] at h3
  have e : ev D (lt i) k + s - (m + s) = ev D (lt i) k - m := by ring
  rw [e] at h3
  linarith

section meas
variable {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V} {N : Ω → HalfNode}

theorem meas_lw {f : Ω → Window} (hf : Measurable f) (n i : ℕ) : MeasurableSet {ω | Lw (f ω) n i} := by
  have h1 : MeasurableSet {ω | tsupport (lt i : ℂ → ℝ) ⊆ points (f ω)} :=
    hf (MoT.S05M2.meas_sub (lt i).hasCompactSupport)
  have h2 : Measurable fun ω => greenCov (points (f ω)) (lt i) (lt i) :=
    Lib.N21_2Fin.measurable_greenCov_open (fun ω => (f ω).isOpen)
      (fun K hK => hf (MoT.S05M2.meas_sub hK)) _ _
  exact h1.inter ((MeasurableSet.const _).inter (measurableSet_le h2 measurable_const))

theorem meas_fst {f : Ω → Window} (hf : Measurable f) (n i : ℕ) : MeasurableSet {ω | Fst (f ω) n i} := by
  have : {ω | Fst (f ω) n i} = {ω | Lw (f ω) n i} ∩ ⋂ j, ⋂ (_ : j < i), {ω | Lw (f ω) n j}ᶜ := by
    ext ω; simp only [Fst, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [this]
  exact (meas_lw hf n i).inter (.iInter fun j => .iInter fun _ => (meas_lw hf n j).compl)

theorem meas_reads (hh : Measurable h) (hN : P212.MNode h N) :
    MeasurableSet {ω | Reads (N ω).domain ((N ω).mean * heightGap) (N ω).field} := by
  have e : ∀ ω, Reads (N ω).domain ((N ω).mean * heightGap) (N ω).field ↔
      ∀ j : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ i, Fst (N ω).domain n i →
        |ev V (lt i) (h ω) - (N ω).mean * heightGap| ≤ 1 / ((j : ℝ) + 1) := fun ω => by
    unfold Reads
    refine forall_congr' fun j => exists_congr fun M => forall_congr' fun n => imp_congr_right fun _ =>
      forall_congr' fun i => imp_congr_right fun hi => ?_
    rw [hN.field, ev_restrict (hN.le ω) hi.1.1]
  simp only [e, ofPred_forall, ofPred_exists]
  refine .iInter fun j => .iUnion fun M => .iInter fun n => .iInter fun _ => .iInter fun i =>
    P212.meas_imp (meas_fst hN.dom n i) ?_
  exact measurableSet_le (((measurable_ev V _).comp hh).sub (hN.mean.mul_const _)).abs measurable_const
end meas

/-- **Almost surely the mean is read off the field.** -/
theorem ae_reads {V : Window} (hV : ZBAdmissible V) (m : ℝ) : ∀ᵐ k ∂gffLaw V (fun _ => m), Reads V m k := by
  have hp := P202.isProbability_gff hV m
  have hG : ∀ n i, Fst V n i → (gffLaw V fun _ => m) {k | 1 / ((n : ℝ) + 1) < |ev V (lt i) k - m|} ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * (1 / 4) ^ n) := fun n i hi => by
    have hs := hi.1.1
    set φ := P209.testIn V (lt i) hs with hφ
    have hev : ev V (lt i) = fun k => k φ := by funext k; unfold ev; rw [dite_eq_left hs]
    have hmass : ∫ z, m * φ z = m := by
      rw [integral_const_mul]
      have : ∫ z, φ z = 1 := hi.1.2.1
      rw [this, mul_one]
    have hlaw : (gffLaw V fun _ => m).map (fun k : Fld V => k φ) =
        gaussianReal m (greenCov (points V) (lt i) (lt i)).toNNReal := by
      have h1 := Lib.N26_1Fin.gff_law (Lib.N25_2.gff_gffLaw hV (P202.locInt_const m _)) φ
      simp only [id] at h1
      rw [h1, hmass]; rfl
    have hm : Measurable fun k : Fld V => k φ := measurable_distOn_apply φ
    have h2 : MemLp (fun x : ℝ => x) 2 (gaussianReal m (greenCov (points V) (lt i) (lt i)).toNNReal) :=
      memLp_id_gaussianReal 2
    have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h3 := meas_ge_le_variance_div_sq h2 h0
    have h4 : (gffLaw V fun _ => m) {k | 1 / ((n : ℝ) + 1) < |ev V (lt i) k - m|} ≤
        gaussianReal m (greenCov (points V) (lt i) (lt i)).toNNReal
          {x | 1 / ((n : ℝ) + 1) ≤ |x - ∫ y, y ∂gaussianReal m (greenCov (points V) (lt i) (lt i)).toNNReal|} := by
      rw [integral_id_gaussianReal, ← hlaw, Measure.map_apply hm
        (s := {x : ℝ | 1 / ((n : ℝ) + 1) ≤ |x - m|})
        (measurableSet_le measurable_const (measurable_id.sub measurable_const).abs), hev]
      refine measure_mono fun k hk => ?_
      have h5 : 1 / ((n : ℝ) + 1) < |k φ - m| := hk
      exact h5.le
    refine h4.trans (h3.trans (ENNReal.ofReal_le_ofReal ?_))
    have hvar : Var[fun x : ℝ => x; gaussianReal m (greenCov (points V) (lt i) (lt i)).toNNReal] ≤ (1 / 4) ^ n := by
      rw [variance_fun_id_gaussianReal, Real.coe_toNNReal']
      exact max_le hi.1.2.2 (by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine hvar.trans (le_of_eq ?_)
    field_simp
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (1 / 4 : ℝ) ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 4 : ℝ)) (by norm_num)
    have h2 := (summable_nat_add_iff 1).2 h1
    refine (h2.mul_left 4).congr fun n => ?_
    push_cast; rw [pow_succ (1 / 4 : ℝ)]; ring
  let E : ℕ → Set (Fld V) := fun n => {k | ∃ i, Fst V n i ∧ 1 / ((n : ℝ) + 1) < |ev V (lt i) k - m|}
  have hE : ∀ n, (gffLaw V fun _ => m) (E n) ≤ ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * (1 / 4) ^ n) := fun n => by
    by_cases h : ∃ i, Fst V n i
    · obtain ⟨i, hi⟩ := h
      refine (measure_mono ?_).trans (hG n i hi)
      rintro k ⟨i', hi', hk⟩
      have : i' = i := by
        rcases lt_trichotomy i' i with h | h | h
        · exact (hi.2 _ h hi'.1).elim
        · exact h
        · exact (hi'.2 _ h hi.1).elim
      exact this ▸ hk
    · have : E n = ∅ := eq_empty_of_forall_notMem fun k ⟨i, hi, _⟩ => h ⟨i, hi⟩
      rw [this, measure_empty]; exact zero_le
  have hfin : ∑' n, (gffLaw V fun _ => m) (E n) ≠ ∞ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum hE).trans_lt ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hfin] with k hk j
  obtain ⟨M, hM⟩ := eventually_atTop.1 hk
  refine ⟨max M j, fun n hn i hi => ?_⟩
  have h1 : ¬ 1 / ((n : ℝ) + 1) < |ev V (lt i) k - m| := fun h => hM n ((le_max_left _ _).trans hn) ⟨i, hi, h⟩
  refine (not_lt.1 h1).trans (one_div_le_one_div_of_le (by positivity) ?_)
  have : (j : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  linarith

end CriticalFK.P211
