import CriticalFK.P213Local
import CriticalFK.P213Barrier
import IGBlueprint.Lib.ExtWangWuLevelPath
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.Lib.N77_2FinScl
import IGBlueprint.Lib.N78_Mae
import IGBlueprint.Lib.N4_1PhysicalRecordTrace

/-! P213: with probability at least one half, uniformly in the scale, the level line of weights
`-1, -1` avoids fixed half-disks around `±a`, and this is read from the field off smaller disks. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

/-- The word of the level line. -/
abbrev lineWord : Word := .adjacent (-1) (-1)

theorem lineWord_legal : lineWord.legal := ExtWangWuLevel.legal_adjacent (by norm_num) (by norm_num)
theorem lineWord_ready : lineWord.ready := N5_2.ready_of_legal lineWord_legal
theorem ord4 : ordinary 4 := by norm_num [ordinary]

/-- The half-plane off the closed disks of radius `s` around `±a`. -/
def far (a s : ℝ) : Window :=
  hWin ⊓ ⟨(closedBall (a : ℂ) s ∪ closedBall (-(a : ℂ)) s)ᶜ,
    (isClosed_closedBall.union isClosed_closedBall).isOpen_compl⟩

theorem mem_far {a s : ℝ} {z : ℂ} :
    z ∈ points (far a s) ↔ z ∈ H ∧ z ∉ closedBall (a : ℂ) s ∧ z ∉ closedBall (-(a : ℂ)) s := by
  change z ∈ H ∧ ¬ (_ ∨ _) ↔ _
  rw [not_or]

/-- A cutoff which is `1` near the disks of radius `s` around `±a` and lives in those of radius `r`. -/
theorem exists_cutoff {a s r : ℝ} (hs : 0 < s) (hsr : s < r) : ∃ χ : ℂ → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ HasCompactSupport χ ∧
      tsupport χ ∩ H ⊆ ears a r ∧ tsupport (fun z => 1 - χ z) ∩ H ⊆ points (far a s) := by
  let f (c : ℂ) : ContDiffBump c := ⟨(2 * s + r) / 3, (s + 2 * r) / 3, by linarith, by linarith⟩
  let χ : ℂ → ℝ := fun z => 1 - (1 - f a z) * (1 - f (-a) z)
  have h01 : ∀ c z, 0 ≤ f c z ∧ f c z ≤ 1 := fun c z => ⟨(f c).nonneg, (f c).le_one⟩
  have hts : tsupport χ ⊆ closedBall (a : ℂ) ((s + 2 * r) / 3) ∪ closedBall (-(a : ℂ)) ((s + 2 * r) / 3) := by
    refine closure_minimal (fun z hz => ?_) (isClosed_closedBall.union isClosed_closedBall)
    by_contra hn
    rw [mem_union, not_or] at hn
    have e1 : f a z = 0 := (f a).zero_of_le_dist (by simpa using (not_le.1 hn.1).le)
    have e2 : f (-a) z = 0 := (f (-a)).zero_of_le_dist (by simpa using (not_le.1 hn.2).le)
    exact hz (by simp [χ, e1, e2])
  refine ⟨χ, ?_, fun z => ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub ((contDiff_const.sub (f a).contDiff).mul (contDiff_const.sub (f (-a)).contDiff))
  · obtain ⟨h1, h2⟩ := h01 a z
    obtain ⟨h3, h4⟩ := h01 (-a) z
    constructor <;> simp only [χ] <;> nlinarith
  · exact ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_tsupport _) hts
  · rintro z ⟨hz, hzH⟩
    exact ⟨hzH, (hts hz).imp (fun h => closedBall_subset_ball (by linarith) h)
      (fun h => closedBall_subset_ball (by linarith) h)⟩
  · rintro z ⟨hz, hzH⟩
    have key : ∀ c : ℂ, (∀ w, f c w = 1 → 1 - χ w = 0) → z ∉ closedBall c s := by
      intro c hc hzc
      have hsub : tsupport (fun z => 1 - χ z) ⊆ (ball c ((2 * s + r) / 3))ᶜ := by
        refine closure_minimal (fun w hw hb => hw (hc w ?_)) isOpen_ball.isClosed_compl
        exact (f c).one_of_mem_closedBall (ball_subset_closedBall hb)
      exact hsub hz (closedBall_subset_ball (by linarith) hzc)
    exact mem_far.2 ⟨hzH, key a fun w hw => by simp [χ, hw], key (-a) fun w hw => by simp [χ, hw]⟩

theorem disjoint_ears_dil {a r : ℝ} (ha : 0 < a) (c : Curve) :
    Disjoint (c.map (dilation a)).finiteTrace (ears a (a * r)) ↔ Disjoint c.finiteTrace (ears 1 r) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have ht : (c.map (dilation a)).trace = dilation a '' c.trace :=
    N4_1.trace_map_compact isCompact_univ (subset_univ _) (N61_1.continuous_dilation ha.ne').continuousOn
  have hd : ∀ z : ℂ, dilation a (pt z) = pt (a * z) := fun z => rfl
  have hE : ∀ z : ℂ, (a : ℂ) * z ∈ ears a (a * r) ↔ z ∈ ears 1 r := by
    intro z
    have h1 : ((a : ℂ) * z).im = a * z.im := by simp
    have n1 : dist ((a : ℂ) * z) a = a * dist z (1 : ℝ) := by
      rw [dist_eq_norm, dist_eq_norm, show (a : ℂ) * z - a = a * (z - (1 : ℝ)) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ha.le]
    have n2 : dist ((a : ℂ) * z) (-a) = a * dist z (-((1 : ℝ) : ℂ)) := by
      rw [dist_eq_norm, dist_eq_norm, show (a : ℂ) * z - -a = a * (z - -((1 : ℝ) : ℂ)) by push_cast; ring, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ha.le]
    simp only [ears, mem_inter_iff, mem_union, mem_ball, n1, n2, mul_lt_mul_iff_right₀ ha]
    refine and_congr ?_ Iff.rfl
    show 0 < (_ : ℂ).im ↔ 0 < (_ : ℂ).im
    rw [h1, mul_pos_iff_of_pos_left ha]
  rw [Set.disjoint_left, Set.disjoint_left]
  constructor
  · intro h z hz he
    refine h (a := (a : ℂ) * z) ?_ ((hE z).2 he)
    show pt ((a : ℂ) * z) ∈ (c.map (dilation a)).trace
    rw [ht]; exact ⟨_, hz, hd z⟩
  · intro h z hz he
    have hz : pt z ∈ (c.map (dilation a)).trace := hz
    have e : z = a * (z / a) := by field_simp
    rw [e, ← hd, ht] at hz
    obtain ⟨q, hq, hqe⟩ := hz
    rw [e] at he
    refine h ?_ ((hE _).1 he)
    show pt (z / a) ∈ c.trace
    rwa [← N61_1.dilation_injective ha.ne' hqe]

theorem measurableSet_avoid (a r : ℝ) : MeasurableSet {c : Curve | Disjoint c.finiteTrace (ears a r)} := by
  have := (N4_5ZR.measurableSet_meet (isOpen_ears a r)).compl
  convert this using 1
  ext c
  simp [Set.disjoint_iff_inter_eq_empty, Set.not_nonempty_iff_eq_empty]

/-- **The uniform half-plane input.** -/
theorem model : ∃ r s : ℝ, 0 < s ∧ s < r ∧ r < 1 ∧ ∀ a : ℝ, 0 < a →
    ∃ Γ : Set (Fld (far a (a * s))), MeasurableSet Γ ∧
      (∀ᵐ x ∂paired 4 lineWord, restrictField (far a (a * s)) x.2 ∈ Γ ↔ Disjoint x.1.finiteTrace (ears a (a * r))) ∧
      1 / 2 ≤ chordal 4 lineWord {c | Disjoint c.finiteTrace (ears a (a * r))} := by
  have hP : IsProbabilityMeasure (chordal 4 lineWord) := by
    rw [← N78_Mae.graph_law (by norm_num) lineWord_ready.1]
    have : IsProbabilityMeasure (lineWord.field 4) := N7_1F.isProb_word 4 lineWord
    exact (Measure.isProbabilityMeasure_map_iff (N7_4Fin.meas_graph (by norm_num) lineWord_ready.1).aemeasurable).2 this
  have hr : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 / 2 ≤ chordal 4 lineWord {c | Disjoint c.finiteTrace (ears 1 r)} := by
    have hmono : Monotone fun n : ℕ => {c : Curve | Disjoint c.finiteTrace (ears 1 (1 / (n + 2 : ℝ)))} := by
      intro n m hnm c hc
      refine Disjoint.mono_right ?_ hc
      have : (1 : ℝ) / (m + 2) ≤ 1 / (n + 2) := by gcongr
      exact inter_subset_inter_right _ (union_subset_union (ball_subset_ball this) (ball_subset_ball this))
    have hlim := tendsto_measure_iUnion_atTop (μ := chordal 4 lineWord) hmono
    have hone : chordal 4 lineWord (⋃ n : ℕ, {c : Curve | Disjoint c.finiteTrace (ears 1 (1 / (n + 2 : ℝ)))}) = 1 := by
      rw [prob_compl_eq_zero_iff₀ (NullMeasurableSet.iUnion fun n => (measurableSet_avoid _ _).nullMeasurableSet) |>.symm]
      change ∀ᵐ c ∂chordal 4 lineWord, c ∈ ⋃ n : ℕ, {c : Curve | Disjoint c.finiteTrace (ears 1 (1 / (n + 2 : ℝ)))}
      filter_upwards [N14_2.ordinary_polar ord4 lineWord_legal one_ne_zero,
        N14_2.ordinary_polar ord4 lineWord_legal (neg_ne_zero.2 one_ne_zero)] with c h1 h2
      have hcl : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
      have n1 : ((1 : ℝ) : ℂ) ∉ c.finiteTrace := h1
      have n2 : -((1 : ℝ) : ℂ) ∉ c.finiteTrace := by
        have : ((-1 : ℝ) : ℂ) ∉ c.finiteTrace := h2
        simpa using this
      obtain ⟨e1, he1, hb1⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds n1)
      obtain ⟨e2, he2, hb2⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds n2)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min he1 he2)
      have hn' : (1 : ℝ) / (n + 2) ≤ min e1 e2 := le_trans (by gcongr; norm_num) hn.le
      refine mem_iUnion.2 ⟨n, Set.disjoint_left.2 fun z hz he => ?_⟩
      rcases he.2 with h | h
      · exact hb1 (ball_subset_ball (hn'.trans (min_le_left _ _)) h) hz
      · exact hb2 (ball_subset_ball (hn'.trans (min_le_right _ _)) h) hz
    rw [hone] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by
      simp))).exists
    refine ⟨1 / (n + 2 : ℝ), by positivity, ?_, hn.le⟩
    rw [div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  obtain ⟨r, hr0, hr1, hr⟩ := hr
  refine ⟨r, r / 2, by linarith, by linarith, hr1, fun a ha => ?_⟩
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := exists_cutoff (a := a) (s := a * (r / 2)) (r := a * r) (by positivity) (by nlinarith)
  obtain ⟨Γ, hΓ, h⟩ := chord_local ord4 lineWord_ready (isOpen_ears a (a * r)) inter_subset_left c1 c2 c3 c4
    (O := far a (a * (r / 2))) inf_le_left c5
  refine ⟨Γ, hΓ, h, ?_⟩
  rw [← N77_2Fin.adj_scale (k := 4) (by norm_num) (-1) (-1) ha,
    Measure.map_apply (N61_1.measurable_cmap (N61_1.continuous_dilation ha.ne')) (measurableSet_avoid _ _)]
  simpa only [preimage_ofPred_eq, disjoint_ears_dil ha] using hr

end CriticalFK.P213
