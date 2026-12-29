import CriticalFK.P475Read
import CriticalFK.P151Readout

/-! P754, part 3: the branches with matched jumps and the intrinsic clock form a Borel set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P754
open S07

theorem measurable_ncard {X : Type*} [MeasurableSpace X] {N : X → Set ℕ} (h : ∀ n, MeasurableSet {x | n ∈ N x}) :
    Measurable fun x => ((N x).ncard : ℝ) := by
  have e : (fun x => ((N x).ncard : ℝ)) = fun x => (∑' n, {x | n ∈ N x}.indicator (fun _ => (1 : ℝ≥0∞)) x).toReal := by
    funext x
    have h1 : (∑' n, {x | n ∈ N x}.indicator (fun _ => (1 : ℝ≥0∞)) x) = ∑' _ : N x, (1 : ℝ≥0∞) := by
      rw [tsum_subtype (N x) fun _ => (1 : ℝ≥0∞)]; rfl
    rw [h1, ENNReal.tsum_set_one, Set.ncard]
    rcases (N x).finite_or_infinite with hf | hf
    · rw [← hf.cast_ncard_eq]; simp
    · rw [hf.encard_eq]; simp
  rw [e]
  exact (Measurable.tsum fun n => measurable_const.indicator (h n)).ennreal_toReal

theorem measurable_count (a : Side) (ε : ℝ) (t : ℝ≥0) : Measurable fun v : CornerPath => positiveCount v a ε t := by
  refine measurable_ncard fun n => ?_
  have hc := P156.measurable_code n
  have e : {v : CornerPath | n ∈ {n | ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 ≤ t ∧ ε < sideJump v a j.1}} =
      {v | (P142.code (jumpEnumeration v n)).1 = 1} ∩ ({v | (P142.code (jumpEnumeration v n)).2.2 = a} ∩
        ({v | (P142.code (jumpEnumeration v n)).2.1 ≤ t} ∩ {v | ε < sideJump v a (P142.code (jumpEnumeration v n)).2.1})) := by
    ext v
    simp only [mem_ofPred_eq, mem_inter_iff]
    rcases jumpEnumeration v n with _ | j
    · simp [P142.code]
    · simp [P142.code]
  rw [e]
  exact (hc.fst (measurableSet_singleton 1)).inter ((hc.snd.snd (measurableSet_singleton a)).inter
    ((measurableSet_le hc.snd.fst measurable_const).inter
      (measurableSet_lt measurable_const ((P156.measurable_sideJump a).comp (measurable_id.prodMk hc.snd.fst)))))

/-- A countable dense set of times. -/
def Dt (n : ℕ) : ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 n

theorem exists_Dt {s t : ℝ≥0} (h : s < t) : ∃ n, Dt n ∈ Ioo s t :=
  (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)

/-- The count does not change just after `t`. -/
theorem count_right (v : CornerPath) (a : Side) {t r : ℝ≥0} (htr : t < r) (hr : (r : ℝ≥0∞) < v.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ u, t < u ∧ u ≤ r ∧ ∀ s, t ≤ s → s < u → positiveCount v a ε s = positiveCount v a ε t := by
  have hf : (P229.bigJumps (sidePath v a) ε r ∩ Ioi t).Finite :=
    ((P151.finite_largeJumps (P142.cadlag_side v a) hε r).subset fun u hu =>
      ⟨hu.1, lt_of_lt_of_le hu.2 (le_abs_self _)⟩).inter_of_left _
  have hn : (P229.bigJumps (sidePath v a) ε r ∩ Ioi t)ᶜ ∈ 𝓝[≥] t :=
    mem_nhdsWithin_of_mem_nhds (hf.isClosed.isOpen_compl.mem_nhds fun k => lt_irrefl t k.2)
  obtain ⟨u, hu, hs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' htr).1 hn
  refine ⟨min u r, lt_min hu htr, min_le_right _ _, fun s h1 h2 => ?_⟩
  have hsr : s ≤ r := h2.le.trans (min_le_right _ _)
  rw [P151.count_eq v a ((ENNReal.coe_le_coe.2 hsr).trans_lt hr) hε,
    P151.count_eq v a ((ENNReal.coe_lt_coe.2 htr).trans hr) hε]
  congr 2
  ext x
  constructor
  · rintro ⟨⟨h3, h4⟩, h5⟩
    refine ⟨⟨h3, not_lt.1 fun h6 => ?_⟩, h5⟩
    exact hs ⟨h6.le, h4.trans_lt (h2.trans_le (min_le_left _ _))⟩ ⟨⟨⟨h3, h4.trans hsr⟩, h5⟩, h6⟩
  · rintro ⟨⟨h3, h4⟩, h5⟩
    exact ⟨⟨h3, h4.trans h1⟩, h5⟩

theorem clock_iff (v : CornerPath) : IntrinsicClock v ↔ ∀ i, (Dt i : ℝ≥0∞) < v.1 → ∀ a : Side, ∀ m : ℕ, ∃ N, ∀ n ≥ N, ∀ k,
    Dt k ≤ Dt i → |2 * (1 / 2 : ℝ) ^ n * positiveCount v a ((1 / 2 : ℝ) ^ n) (Dt k) - Dt k| ≤ 1 / ((m : ℝ) + 1) := by
  constructor
  · intro h i hi a m
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h (Dt i) hi a).2 (1 / ((m : ℝ) + 1)) (by positivity))
    exact ⟨N, fun n hn k hk => (hN n hn _ hk).le⟩
  · intro h T hT a
    refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · refine (P151.slots_bij v a hT (p := fun x => ε < x) (not_lt.2 (le_of_lt hε))).finite_iff_finite.2 ?_
      exact (P151.finite_largeJumps (P142.cadlag_side v a) hε T).subset fun u hu =>
        ⟨hu.1, lt_of_lt_of_le hu.2 (le_abs_self _)⟩
    · obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
      obtain ⟨i, hi1, hi2⟩ := exists_Dt (ENNReal.coe_lt_coe.1 hr1)
      have hi : (Dt i : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hi2).trans hr2
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h i hi a m
      filter_upwards [eventually_ge_atTop N] with n hn t ht
      refine lt_of_le_of_lt (le_of_forall_pos_le_add fun δ hδ => ?_) hm
      obtain ⟨u, h1, h2, h3⟩ := count_right v a (ht.trans_lt hi1) hi (ε := (1 / 2 : ℝ) ^ n) (by positivity)
      obtain ⟨k, hk1, hk2⟩ := exists_Dt (lt_min h1 (lt_add_of_pos_right t (Real.toNNReal_pos.2 hδ)))
      have h4 := hN n hn k ((hk2.le.trans (min_le_left _ _)).trans h2)
      rw [h3 _ hk1.le (hk2.trans_le (min_le_left _ _))] at h4
      have h5 : (Dt k : ℝ) < t + δ := by
        have := NNReal.coe_lt_coe.2 (hk2.trans_le (min_le_right _ _))
        rwa [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at this
      have h6 : (t : ℝ) < Dt k := NNReal.coe_lt_coe.2 hk1
      rw [abs_le] at h4 ⊢
      constructor <;> linarith [h4.1, h4.2]

theorem side_countable : Countable Side :=
  Function.Injective.countable (f := fun a : Side => decide (a = .left)) (by rintro (_ | _) (_ | _) h <;> simp_all)

theorem measurableSet_clock : MeasurableSet {v : CornerPath | IntrinsicClock v} := by
  have := side_countable
  simp only [clock_iff]
  refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.imp ?_ (Measurable.forall fun a => Measurable.forall fun m =>
    Measurable.exists fun N => Measurable.forall fun n => Measurable.imp measurable_const (Measurable.forall fun k =>
      Measurable.imp measurable_const ?_)))
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_fst)
  · exact measurableSet_setOfPred.1 (measurableSet_le
      (((measurable_const.mul (measurable_count a _ _)).sub measurable_const).abs) measurable_const)

/-- What the first clause of `MatchedJumps` reads of a cut. -/
def rd (o : Option (S05.PinchDisk S05.D)) : Bool × ℝ≥0 × Bool × Bool × ℝ :=
  o.elim (false, 0, false, false, 0) fun c => (true, c.time, c.side, c.positive, c.perimeter)

theorem meas_rd : Measurable rd :=
  P158.opt_meas (measurable_const.prodMk (P158.meas_pinch.snd.fst.prodMk (P158.meas_pinch.snd.snd.fst.prodMk
    (P158.meas_pinch.snd.snd.snd.fst.prodMk P158.meas_pinch.snd.snd.snd.snd.fst))))

theorem matched_iff (b : CriticalBranch) : MatchedJumps b ↔
    (∀ n, (rd (b.exploration.offspring n)).1 = true → ∃ a : Side, toBool a = (rd (b.exploration.offspring n)).2.2.1 ∧
      (0 < (rd (b.exploration.offspring n)).2.1 ∧ ((rd (b.exploration.offspring n)).2.1 : ℝ≥0∞) < (branchPath b).1 ∧
        ¬ sideJump (branchPath b) a (rd (b.exploration.offspring n)).2.1 = 0) ∧
      (rd (b.exploration.offspring n)).2.2.2.2 = |sideJump (branchPath b) a (rd (b.exploration.offspring n)).2.1| ∧
      ((rd (b.exploration.offspring n)).2.2.2.1 = true ↔ 0 < sideJump (branchPath b) a (rd (b.exploration.offspring n)).2.1)) ∧
    ∀ k, (P142.code (jumpEnumeration (branchPath b) k)).1 = 1 →
      (∃ n, P475.Fit k n b) ∧ ∀ n m, P475.Fit k n b → P475.Fit k m b → n = m := by
  have hE := P142.isJumpEnumeration.2 (branchPath b)
  have hF : ∀ k j n, jumpEnumeration (branchPath b) k = some j →
      (P475.Fit k n b ↔ ∃ c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = toBool j.2) := by
    intro k j n hk
    unfold P475.Fit P475.tsd
    rw [hk]
    rcases b.exploration.offspring n with _ | c <;> simp [P142.code]
  refine and_congr (forall_congr' fun n => ?_) ⟨fun h k hk => ?_, fun h j hj => ?_⟩
  · rcases b.exploration.offspring n with _ | c
    · simp [rd]
    · simp only [rd, Option.elim_some, Option.some.injEq, forall_eq', IsJump, forall_const, ne_eq]
  · obtain ⟨j, hj⟩ : ∃ j, jumpEnumeration (branchPath b) k = some j := by
      rcases hk' : jumpEnumeration (branchPath b) k with _ | j
      · rw [hk'] at hk; simp [P142.code] at hk
      · exact ⟨j, rfl⟩
    simp only [hF k j _ hj]
    have hu := h j ((hE.1 j).2 ⟨k, hj⟩)
    exact ⟨hu.exists, fun n m => hu.unique⟩
  · obtain ⟨k, hk⟩ := (hE.1 j).1 hj
    obtain ⟨⟨n, hn⟩, hu⟩ := h k (by rw [hk]; rfl)
    exact ⟨n, (hF k j n hk).1 hn, fun m hm => hu m n ((hF k j m hk).2 hm) hn⟩

theorem measurableSet_matched : MeasurableSet {b : CriticalBranch | MatchedJumps b} := by
  have := side_countable
  simp only [matched_iff]
  have hp := S07.measurable_branchPath (D := S05.D)
  refine (measurableSet_setOfPred.2 (Measurable.forall fun n => ?_)).inter (measurableSet_setOfPred.2 (Measurable.forall fun k => ?_))
  · have hr := meas_rd.comp (P158.meas_off n)
    have hj : ∀ a, Measurable fun b : CriticalBranch => sideJump (branchPath b) a (rd (b.exploration.offspring n)).2.1 :=
      fun a => (P156.measurable_sideJump a).comp (hp.prodMk hr.snd.fst)
    refine Measurable.imp (measurableSet_setOfPred.1 (hr.fst (measurableSet_singleton true))) (Measurable.exists fun a => ?_)
    refine measurableSet_setOfPred.1 ((measurableSet_eq_fun measurable_const hr.snd.snd.fst).inter
      (((measurableSet_lt measurable_const hr.snd.fst).inter ((measurableSet_lt hr.snd.fst.coe_nnreal_ennreal hp.fst).inter
        (measurableSet_eq_fun (hj a) measurable_const).compl)).inter
      ((measurableSet_eq_fun hr.snd.snd.snd.snd (hj a).abs).inter ?_)))
    exact measurableSet_setOfPred.2 (Measurable.iff (measurableSet_setOfPred.1 (hr.snd.snd.snd.fst (measurableSet_singleton true)))
      (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (hj a))))
  · have hc := (P156.measurable_code k).comp hp
    have hF : ∀ n, Measurable fun b : CriticalBranch => P475.Fit k n b := fun n => measurableSet_setOfPred.1 (P475.meas_Fit k n)
    exact Measurable.imp (measurableSet_setOfPred.1 (hc.fst (measurableSet_singleton 1)))
      (Measurable.and (Measurable.exists hF) (Measurable.forall fun n => Measurable.forall fun m =>
        (hF n).imp ((hF m).imp measurable_const)))

/-- The two properties together, as one event. -/
def Good (b : CriticalBranch) : Prop := MatchedJumps b ∧ IntrinsicClock (branchPath b)

theorem measurableSet_good : MeasurableSet {b : CriticalBranch | Good b} :=
  measurableSet_matched.inter (S07.measurable_branchPath (D := S05.D) measurableSet_clock)

#print axioms measurableSet_good
end CriticalFK.P754
