import CriticalFK.P464Scale
import CriticalFK.P464PastTwo
import CriticalFK.P106Gen

/-! P464, `Q13_grid`, 35: **at a fixed capacity the trunk almost surely is not at the first contact with a loop** (`ae_nb`), and the events
`{kap s ≤ clock t}` are measurable (`meas_cap`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S44

theorem rat_dense : DenseRange S05.rationalTime := by
  refine dense_iff_inter_open.2 fun U hU ⟨t, ht⟩ => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU t ht
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
  have hq : (0 : ℝ) ≤ q := t.2.trans h1.le
  have e : ((S05.rationalTime (Encodable.encode q) : ℝ≥0) : ℝ) = q := by
    unfold S05.rationalTime; rw [Encodable.encodek]; exact Real.coe_toNNReal _ hq
  refine ⟨_, hb ?_, mem_range_self (Encodable.encode q)⟩
  rw [Metric.mem_ball, NNReal.dist_eq, e, abs_lt]
  constructor <;> linarith

/-- The point of the trunk at the capacity `s`. -/
def etS (s : ℝ≥0) (h : HField) : ℂ := (sW (S44.line h)).η s

theorem etS_meas (h2 : Q13_trunk) (s : ℝ≥0) : Measurable (etS s) :=
  (Lib.PathMeasurable.measurable_eta_at s).comp ((Lib.N78_Kmv.measurable_stageOf w1).comp h2.1)

theorem mc_trunk (u : ℝ≥0) : Measurable fun g : S05.Geometry => g.trunk u :=
  (measurable_pi_apply u).comp (measurable_fst.comp (measurable_snd.comp P106.geometry_measurable))
theorem mc_clock (u : ℝ≥0) : Measurable fun g : S05.Geometry => g.clock u :=
  (measurable_pi_apply u).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    P106.geometry_measurable)))))

/-- The trunk at a random time. -/
theorem trunk_at_meas (hC : CritMap_exists) {T : HField → ℝ≥0} (hT : Measurable T) : Measurable fun h => (S44.crit h).trunk (T h) :=
  meas_eval (u := fun r h => (S44.crit h).trunk r) (fun h => (steady_crit h).2.1) (fun r => (mc_trunk r).comp (crit_spec hC).1) hT

theorem meas_atom (hC : CritMap_exists) (h2 : Q13_trunk) (p s : ℝ≥0) : MeasurableSet {h | (S44.crit h).trunk ((S44.crit h).clock p) = etS s h} :=
  measurableSet_eq_fun (trunk_at_meas hC ((mc_clock p).comp (crit_spec hC).1)) (etS_meas h2 s)

/-- The event `{kap s ≤ clock t}`. -/
def capEv (s t : ℝ≥0) : Set HField :=
  ⋂ n : ℕ, ⋃ q : ℕ, {h : HField | dist ((S44.crit h).trunk (min (S05.rationalTime q) ((S44.crit h).clock t))) (etS s h) < 1 / (n + 1)}

theorem capEv_meas (hC : CritMap_exists) (h2 : Q13_trunk) (s t : ℝ≥0) : MeasurableSet (capEv s t) :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ => measurableSet_lt
    ((trunk_at_meas hC (measurable_const.min ((mc_clock t).comp (crit_spec hC).1))).dist (etS_meas h2 s)) measurable_const

theorem capEv_iff {h : HField} (S : Sd h (S44.crit h)) (s t : ℝ≥0) : h ∈ capEv s t ↔ kap h s ≤ (S44.crit h).clock t := by
  obtain ⟨m, su, e⟩ := kap_spec S.nice S.whole
  have hc : Continuous (S44.crit h).trunk := (steady_crit h).2.1
  have e1 : etS s h = (S44.crit h).trunk (kap h s) := by rw [S.tour.trunk, e]; rfl
  simp only [capEv, mem_iInter, mem_iUnion, mem_ofPred_eq]
  constructor
  · intro H
    have h1 : etS s h ∈ closure ((S44.crit h).trunk '' Icc 0 ((S44.crit h).clock t)) := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq⟩ := H n
      exact ⟨_, ⟨_, ⟨zero_le, min_le_right _ _⟩, rfl⟩, by rw [dist_comm]; exact hq.trans hn⟩
    rw [(isCompact_Icc.image hc).isClosed.closure_eq, e1] at h1
    obtain ⟨u, hu, k⟩ := h1
    rw [S.tour.trunk, S.tour.trunk] at k
    rw [← S.nice.inj k]; exact hu.2
  · intro H n
    have hf : Continuous fun r => (S44.crit h).trunk (min r ((S44.crit h).clock t)) := hc.comp (continuous_id.min continuous_const)
    have ho : IsOpen {r | dist ((S44.crit h).trunk (min r ((S44.crit h).clock t))) (etS s h) < 1 / ((n : ℝ) + 1)} := isOpen_lt (hf.dist continuous_const) continuous_const
    obtain ⟨q, hq⟩ := rat_dense.exists_mem_open ho ⟨kap h s, by
      show dist _ _ < _
      rw [min_eq_left H, ← e1, dist_self]; positivity⟩
    exact ⟨q, hq⟩

/-- Some capacity is good. -/
theorem some_nb (hC : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_dense) : ∃ s : ℝ≥0, 0 < s ∧ ∀ᵐ h ∂zeroLaw, Nb s h := by
  have hS := ae_Sd hC h2 h3 h4
  have hP : IsProbabilityMeasure zeroLaw := P202.isProbability_gff IGBlueprint.Lib.N7_1F.hWin_adm 0
  let E : ℕ → ℝ≥0 → Set HField := fun q s => {h | (S44.crit h).trunk ((S44.crit h).clock (S05.rationalTime q)) = etS s h}
  have key : ∀ q, {s | 0 < zeroLaw (E q s)}.Countable := fun q => by
    refine Measure.countable_meas_pos_of_disjoint_iUnion₀ (fun s => (meas_atom hC h2 _ s).nullMeasurableSet) fun s s' hs => ?_
    refine measure_mono_null (t := {h | ¬ Sd h (S44.crit h)}) (fun h hh S => hs ?_) hS
    obtain ⟨m, su, e⟩ := kap_spec S.nice S.whole
    have k : etS s h = etS s' h := (show _ = etS s h from hh.1).symm.trans hh.2
    unfold etS at k
    rw [← e, ← e] at k
    exact m.injective (S.nice.inj k)
  have hu : ¬ (Ioi (0 : ℝ≥0)).Countable := fun h => by
    have h' : (Ioi (0 : ℝ)).Countable := by
      refine (h.image fun r : ℝ≥0 => (r : ℝ)).mono fun r hr => ?_
      have hr : 0 < r := hr
      exact ⟨(⟨r, hr.le⟩ : ℝ≥0), hr, rfl⟩
    exact absurd (h'.measure_zero volume) (by simp)
  obtain ⟨s, hs, hn⟩ := not_subset.1 fun h => hu ((countable_iUnion key).mono h)
  refine ⟨s, hs, ?_⟩
  simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_lt, nonpos_iff_eq_zero] at hn
  filter_upwards [hS, ae_all_iff.2 fun q => measure_eq_zero_iff_ae_notMem.1 (hn q)] with h S H n hM k
  obtain ⟨j, ⟨a, b, hj, T⟩, -⟩ := S.tour.all n hM
  refine H j ?_
  show (S44.crit h).trunk _ = _
  rw [S.tour.trunk, T.still _ (Ioo_subset_Icc_self (S.tour.names j a b hj).1), k]
  exact (kap_spec S.nice S.whole).2.2 s

theorem ae_nb (hU : S43.U6_1a) (hC : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_dense) (s : ℝ≥0) : ∀ᵐ h ∂zeroLaw, Nb s h := by
  rcases eq_or_ne s 0 with rfl | hs
  · filter_upwards [ae_Sd hC h2 h3 h4] with h S n hM k
    have h1 := P466.ring_im (S.nice.inside _ hM.1) (S.nice.contact_mem hM)
    rw [k, kap_zero S.nice S.whole, trunk_zero S.nice S.whole] at h1
    simp at h1
  · obtain ⟨s0, h0, H⟩ := some_nb hC h2 h3 h4
    have hs : 0 < s := pos_iff_ne_zero.2 hs
    refine nb_scale hU h2 h3 (ρ := NNReal.sqrt (s / s0)) (NNReal.sqrt_pos.2 (div_pos hs h0)) ?_
    rwa [inv_pow, NNReal.sq_sqrt, inv_div, div_mul_cancel₀ _ hs.ne']

end CriticalFK.P464
