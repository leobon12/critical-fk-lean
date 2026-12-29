import CriticalFK.P184Swallow
import CriticalFK.P184Time

/-! P184, part 4. The negative aperture clause of L4.8 for the approximating branches, at
the state which swallows the height in the limit. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P184
open CriticalFK.S07 CriticalFK.S09

/-- What is used of the stack rule at the state `s`. -/
def NegAt (e : S05.E) (s : ℝ≥0) : Prop :=
  ∀ k c a h, e.offspring k = some c → S05.Survives e c.time → c.positive = false → s < c.time →
    e.remaining s = some a → 0 < h → h < S05.sideValue (e.lengths.val s) c.side →
    h ∈ S05.aperture e.lengths c.side c.time → S05.StrictBetween e.lengths c.side s c.time h →
    a.point c.side h = c.image (h - S05.sideValue (e.lengths.val c.time) c.side)

/-- In a negative aperture the physical point is the label of the child. -/
theorem aperture_point {b : CriticalBranch} (hreg : CornerRegular (branchPath b)) {a : Side} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < (branchPath b).1) {d : S05.PinchDisk S05.D}
    (hd : jumpComponent b s a = some d) (hneg : d.positive = false) {w : ℝ}
    (h1 : contourBefore (branchPath b) a s < w) (h2 : w < contourAfter (branchPath b) a s) :
    branchPoint b a w =
      d.image (contourHeight (branchPath b) a w - sidePath (branchPath b) a s) := by
  have hw1 : 1 < w := by linarith [P183.before_ge (branchPath b) a s, s.coe_nonneg]
  have hw2 := h2.trans (P183.after_lt_end hreg.2.1 a hs)
  rw [branchPoint, dite_eq_left ⟨by linarith, hw2.le⟩]
  unfold occurrenceImage
  simp only [not_le.2 hw1, not_le.2 hw2, ite_false, P183.time_eq _ a h1.le h2.le, h1, h2,
    and_self, ite_true, hd, hneg]
  rfl

theorem jumpComponent_some {b : CriticalBranch} (hM : MatchedJumps b) {a : Side} {s : ℝ≥0}
    (hj : IsJump (branchPath b) (s, a)) : ∃ j d, b.exploration.offspring j = some d ∧
      d.time = s ∧ d.side = toBool a ∧ jumpComponent b s a = some d := by
  have h : ∃ n c, b.exploration.offspring n = some c ∧ c.time = s ∧ c.side = toBool a :=
    (hM.2 (s, a) hj).exists
  obtain ⟨c, hc, h1, h2⟩ := Nat.find_spec h
  exact ⟨_, c, hc, h1, h2, by rw [jumpComponent, dite_eq_left h, hc]⟩

theorem toBool_inj {a a' : Side} (h : toBool a = toBool a') : a = a' := by
  revert h; cases a <;> cases a' <;> simp [S07.toBool]

theorem timeClose_of {x : ℕ → CriticalBranch} {b : CriticalBranch} (hL : LocalBranchConverges x b)
    {H : ℝ≥0} (hH : (H : ℝ≥0∞) < b.exploration.lifetime)
    (hc : ContinuousAt b.exploration.lengths.val H) :
    ∃ l, TimeClose (branchPath b) (fun n => branchPath (x n)) l H := by
  obtain ⟨l, h1, h2⟩ := hL.2.2.2.2.1 H hH hc
  refine ⟨l, h1, fun ε hε => ?_⟩
  filter_upwards [h2 ε hε] with n hn t ht
  exact ⟨(hn t ht).1, fun a => (side_dist (branchPath (x n)) (branchPath b) a _ _).trans_lt (hn t ht).2.1⟩

/-- How the approximating states sit at the limiting state. -/
def FrontTime (x : ℕ → CriticalBranch) (b : CriticalBranch) (t : ℝ≥0) (tn : ℕ → ℝ≥0) : Prop :=
  Tendsto tn atTop (𝓝 t) ∧
    ((∃ a, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ |sideJump (branchPath (x n)) a (tn n)|) ∨
      ContinuousAt b.exploration.lengths.val t)

theorem side_continuousAt {b : CriticalBranch} {t : ℝ≥0} (h : ContinuousAt b.exploration.lengths.val t)
    (a : Side) : ContinuousAt (sidePath (branchPath b) a) t := by
  cases a
  · exact continuous_fst.continuousAt.comp h
  · exact continuous_snd.continuousAt.comp h

/-- The lengths at the approximating states converge. -/
theorem front_length {x : ℕ → CriticalBranch} {b : CriticalBranch} (hL : LocalBranchConverges x b)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < b.exploration.lifetime) {tn : ℕ → ℝ≥0} (hf : FrontTime x b t tn) (a : Side) :
    Tendsto (fun n => sidePath (branchPath (x n)) a (tn n)) atTop (𝓝 (sidePath (branchPath b) a t)) := by
  obtain ⟨T, htT, hTl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  obtain ⟨H, h1, h2, h3⟩ := exists_continuity b.exploration.lengths (ENNReal.coe_lt_coe.1 htT)
  obtain ⟨l, hl⟩ := timeClose_of hL ((ENNReal.coe_lt_coe.2 h2).trans hTl) h3
  have hr := symm_tendsto hl h1 hf.1
  have hX : Tendsto (fun n => sidePath (branchPath b) a ((l n).symm (tn n))) atTop
      (𝓝 (sidePath (branchPath b) a t)) := by
    rcases hf.2 with ⟨a', δ, hδ, hj⟩ | hc
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [align hl h1 hf.1 a' hδ hj] with n hn using by rw [hn]
    · exact (side_continuousAt hc a).tendsto.comp hr
  refine hX.congr_dist (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hl.2 ε hε).and (hr.eventually (Iio_mem_nhds h1)))
  refine ⟨N, fun n hn => ?_⟩
  have h4 := ((hN n hn).1 _ (mem_Iio.1 (hN n hn).2).le).2 a
  rw [OrderIso.apply_symm_apply] at h4
  rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]

theorem transfer {x : ℕ → CriticalBranch} {b : CriticalBranch} (hL : LocalBranchConverges x b)
    (hM : MatchedJumps b)
    (hoff : ∀ n k c, (x n).exploration.offspring k = some c → S05.Survives (x n).exploration c.time ∧
      c.perimeter = |S05.sideValue (S05.jump (x n).exploration.lengths c.time) c.side|)
    {t : ℝ≥0} {tn : ℕ → ℝ≥0} (hf : FrontTime x b t tn) (hneg : ∀ᶠ n in atTop, NegAt (x n).exploration (tn n))
    {a : Side} {h₀ ε : ℝ} (hε : 0 < ε) (hεh : ε < h₀) {s : ℝ≥0} (hs : Swallowed b a t h₀ ε s) :
    ∃ d, jumpComponent b s a = some d ∧ (∃ j, b.exploration.offspring j = some d) ∧
      d.positive = false ∧ d.perimeter = |sideJump (branchPath b) a s| ∧
      ∃ (ds : ℕ → S05.PinchDisk S05.D) (σ : ℕ → ℝ), ChildConverges ds d ∧
        (∀ n, ∃ k, (x n).exploration.offspring k = some (ds n)) ∧
        Tendsto σ atTop (𝓝 (sidePath (branchPath b) a s)) ∧
        ∀ᶠ n in atTop, ∀ h, |h - h₀| < ε / 2 → ∀ c, (x n).exploration.remaining (tn n) = some c →
          c.point (toBool a) h = (ds n).image (h - σ n) := by
  set X := branchPath b with hX
  obtain ⟨j, d, hj, hdt, hds, hjc⟩ := jumpComponent_some hM hs.jump
  have hJ : sideJump X a s < 0 := by rw [sideJump]; linarith [hs.pre, hs.post]
  obtain ⟨a', ha', -, hper, hsgn⟩ := hM.1 j d hj
  have haa : a' = a := toBool_inj (ha'.trans hds)
  rw [haa, hdt] at hper hsgn
  have hdneg : d.positive = false := by
    by_contra h
    exact absurd (hsgn.1 (Bool.eq_true_of_not_eq_false h)) (not_lt.2 hJ.le)
  refine ⟨d, hjc, ⟨j, hj⟩, hdneg, hper, ?_⟩
  obtain ⟨k, ds, hk, hch⟩ := hL.2.2.2.2.2.1 j d hj
  obtain ⟨T, hsT, hTl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs.alive
  obtain ⟨H, h1, h2, h3⟩ := exists_continuity b.exploration.lengths (ENNReal.coe_lt_coe.1 hsT)
  obtain ⟨l, hl⟩ := timeClose_of hL ((ENNReal.coe_lt_coe.2 h2).trans hTl) h3
  have hτ : Tendsto (fun n => (ds n).time) atTop (𝓝 s) := hdt ▸ hch.1
  have hsd : ∀ᶠ n in atTop, (ds n).positive = false ∧ (ds n).side = toBool a := by
    filter_upwards [hch.2.2.1] with n hn using ⟨hn.1.trans hdneg, hn.2.trans hds⟩
  have hperp : 0 < d.perimeter := by rw [hper]; exact abs_pos.2 hJ.ne
  -- the jumps are aligned
  have hal : ∀ᶠ n in atTop, (l n).symm (ds n).time = s := by
    refine align hl h1 hτ a (half_pos hperp) ?_
    filter_upwards [hsd, hch.2.1.eventually (lt_mem_nhds (half_lt_self hperp))] with n hn hp
    have := (hoff n _ _ (hk n)).2
    rw [hn.2] at this
    change _ = |S05.sideValue (S05.jump (branchPath (x n)).2 (ds n).time) (S07.toBool a)| at this
    rw [jump_eq (branchPath (x n))] at this
    rw [← this]; exact hp.le
  -- the lengths stay above on the way from the approximating state
  have hlow : ∀ᶠ n in atTop, ∀ v, (l n).symm (tn n) ≤ v → v < s → h₀ + 3 / 4 * ε ≤ sidePath X a v := by
    rcases hf.2 with ⟨a'', δ, hδ, hjs⟩ | hc
    · filter_upwards [align hl (hs.lt.trans h1) hf.1 a'' hδ hjs] with n hn v hv hvs
      rw [hn] at hv
      linarith [hs.above v hv hvs]
    · have h4 := (side_continuousAt hc a).eventually
        (lt_mem_nhds (show h₀ + 3 / 4 * ε < sidePath X a t by linarith [hs.above t le_rfl hs.lt]))
      obtain ⟨ρ, hρ, h5⟩ := Metric.eventually_nhds_iff.1 h4
      filter_upwards [(symm_tendsto hl (hs.lt.trans h1) hf.1).eventually (Metric.ball_mem_nhds t hρ)]
        with n hn v hv hvs
      rcases le_total t v with h6 | h6
      · linarith [hs.above v h6 hvs]
      · refine (h5 ?_).le
        rw [NNReal.dist_eq, abs_lt] at hn
        have h7 : (((l n).symm (tn n) : ℝ≥0) : ℝ) ≤ v := NNReal.coe_le_coe.2 hv
        have h8 : (v : ℝ) ≤ t := NNReal.coe_le_coe.2 h6
        rw [NNReal.dist_eq, abs_lt]
        constructor <;> linarith [hn.1, hn.2]
  refine ⟨ds, fun n => sidePath (branchPath (x n)) a (ds n).time, hch, fun n => ⟨_, hk n⟩, ?_, ?_⟩
  · refine tendsto_const_nhds.congr_dist (Metric.tendsto_atTop.2 fun η hη => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hl.2 η hη).and hal)
    refine ⟨N, fun n hn => ?_⟩
    have h4 := ((hN n hn).1 s h1.le).2 a
    have h5 : l n s = (ds n).time := by rw [← (hN n hn).2, OrderIso.apply_symm_apply]
    rw [h5] at h4
    rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, Real.dist_eq]
  · filter_upwards [hneg, hsd, hal, hlow, hl.2 (ε / 4) (by positivity),
      (symm_tendsto hl (hs.lt.trans h1) hf.1).eventually (Iio_mem_nhds hs.lt)] with n k1 k2 k3 k4 k5 k6 h hh c hc
    obtain ⟨hh1, hh2⟩ := abs_lt.1 hh
    set Y := branchPath (x n)
    have hls : l n s = (ds n).time := by rw [← k3, OrderIso.apply_symm_apply]
    have hr : l n ((l n).symm (tn n)) = tn n := (l n).apply_symm_apply _
    have hrs : (l n).symm (tn n) < s := k6
    have hclose : ∀ v ≤ H, |sidePath Y a (l n v) - sidePath X a v| < ε / 4 := fun v hv => (k5 v hv).2 a
    have hval : ∀ v, (l n).symm (tn n) ≤ v → v < s → h₀ + ε / 2 ≤ sidePath Y a (l n v) := fun v h6 h7 => by
      linarith [k4 v h6 h7, (abs_lt.1 (hclose v (h7.trans h1).le)).1]
    have hleft : ∀ v, (l n).symm (tn n) < v → v ≤ s → h₀ + ε / 2 ≤ sideLeft Y a (l n v) := fun v h6 h7 => by
      have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, h6⟩
      have h8 : h₀ + 3 / 4 * ε ≤ sideLeft X a v := by
        refine ge_of_tendsto (P183.tendsto_sideLeft X a v) ?_
        filter_upwards [Ioo_mem_nhdsLT h6] with u hu using k4 u hu.1.le (hu.2.trans_le h7)
      linarith [(abs_le.1 (left_close Y (l n) a hclose ((zero_le).trans_lt h6) (h7.trans h1.le))).1]
    have hpost : sidePath Y a (ds n).time ≤ h₀ - ε / 2 := by
      have := (abs_lt.1 (hclose s h1.le)).2
      rw [hls] at this; linarith [hs.post]
    have hpre : h₀ + ε / 2 ≤ sideLeft Y a (ds n).time := by rw [← hls]; exact hleft s hrs le_rfl
    have hgoal := k1 (k n) (ds n) c h (hk n) (hoff n _ _ (hk n)).1 k2.1
      (by rw [← hr, ← hls]; exact (l n).lt_iff_lt.2 hrs) hc (by linarith)
    rw [k2.2, value_eq, value_eq] at hgoal
    refine hgoal ?_ ⟨?_, ?_⟩ ⟨by rw [← hr, ← hls]; exact (l n).lt_iff_lt.2 hrs, fun u hu => ?_⟩
    · have := hval _ le_rfl hrs
      rw [hr] at this
      show h < sidePath Y a (tn n)
      linarith
    · refine (min_le_right _ _).trans_lt ?_
      rw [value_eq]
      show sidePath Y a (ds n).time < h
      linarith
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      change h < S05.sideValue (S05.pre Y.2 (ds n).time) (S07.toBool a)
      rw [pre_eq Y]; linarith
    · have h6 : (l n).symm (tn n) < (l n).symm u := (l n).symm.lt_iff_lt.2 hu.1
      have h7 : (l n).symm u < s := by rw [← k3]; exact (l n).symm.lt_iff_lt.2 hu.2
      have h8 := hval _ h6.le h7
      have h9 := hleft _ h6 h7.le
      rw [OrderIso.apply_symm_apply] at h8 h9
      refine lt_min ?_ ?_
      · change h < S05.sideValue (S05.pre Y.2 u) (S07.toBool a)
        rw [pre_eq Y]; linarith
      · rw [value_eq]; show h < sidePath Y a u; linarith

end CriticalFK.P184
