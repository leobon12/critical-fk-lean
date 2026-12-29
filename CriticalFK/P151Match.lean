import CriticalFK.P184Transfer
import CriticalFK.P149ChildSeparation
import CriticalFK.S07StatementsLifetime

/-! P151, part 4: the cuts and the jumps of the lengths correspond in a local
limit, with side, size and sign, when they do so in the approximating branches. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P151
open S07 P184

/-- What is used of one approximating branch. -/
structure Reg (b : CriticalBranch) : Prop where
  pos : ∀ t : ℝ≥0, (t : ℝ≥0∞) < b.exploration.lifetime →
    b.exploration.lengths.val t ∈ F04.positiveQuadrant
  dead : ∀ t : ℝ≥0, ¬ (t : ℝ≥0∞) < b.exploration.lifetime → b.exploration.lengths.val t = 0
  cut : ∀ (t : ℝ≥0) a, (t : ℝ≥0∞) < b.exploration.lifetime → sideJump (branchPath b) a t ≠ 0 →
    ∃! c, (∃ n, b.exploration.offspring n = some c) ∧ c.time = t ∧ c.side = toBool a
  size : ∀ n c a, b.exploration.offspring n = some c → c.side = toBool a →
    c.perimeter = |sideJump (branchPath b) a c.time| ∧
      (c.positive = true ↔ 0 < sideJump (branchPath b) a c.time)
  alive : ∀ n c, b.exploration.offspring n = some c →
    (c.time : ℝ≥0∞) < b.exploration.lifetime ∧ 0 < c.perimeter
  fin : S05.LocallyFinite b.exploration.offspring
  sep : ∀ i j c, b.exploration.offspring i = some c → b.exploration.offspring j = some c →
    (∃ z ∈ Metric.closedBall (0 : ℂ) 1, c.chart z ≠ 0) → i = j

/-- What is used of the limit. -/
structure LimitReg (c : CriticalBranch) : Prop where
  reg : CornerRegular (branchPath c)
  alive : ∀ n d, c.exploration.offspring n = some d →
    (d.time : ℝ≥0∞) < c.exploration.lifetime ∧ 0 < d.perimeter
  chart : ∀ n d, c.exploration.offspring n = some d →
    ∃ z ∈ Metric.closedBall (0 : ℂ) 1, d.chart z ≠ 0

lemma exists_side (i : Bool) : ∃ a, i = toBool a := by
  cases i
  · exact ⟨.left, rfl⟩
  · exact ⟨.right, rfl⟩

variable {b : ℕ → CriticalBranch} {c : CriticalBranch}

lemma exists_close (hl : LocalBranchConverges b c) {H : ℝ≥0}
    (hH : (H : ℝ≥0∞) < c.exploration.lifetime) (hc : ContinuousAt c.exploration.lengths.val H) :
    ∃ l, TimeClose (branchPath c) (fun n => branchPath (b n)) l H := by
  obtain ⟨l, h1, h2⟩ := hl.2.2.2.2.1 H hH hc
  refine ⟨l, h1, fun ε hε => (h2 ε hε).mono fun n hn t ht => ⟨(hn t ht).1, fun a => ?_⟩⟩
  exact (side_dist (branchPath (b n)) (branchPath c) a _ _).trans_lt (hn t ht).2.1

lemma jump_zero (X : CornerPath) (a : Side) : sideJump X a 0 = 0 := by
  have hb : (𝓝[<] (0 : ℝ≥0)) = ⊥ := nhdsLT_eq_bot_iff.2 (Or.inl isBot_bot)
  rw [sideJump, sideLeft, leftLim_eq_of_eq_bot _ hb, sub_self]

/-- Jumps at corresponding times converge. -/
lemma jump_tendsto {X : CornerPath} {Y : ℕ → CornerPath} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {H : ℝ≥0}
    (hc : TimeClose X Y l H) {t : ℝ≥0} (ht : t ≤ H) (a : Side) :
    Tendsto (fun n => sideJump (Y n) a (l n t)) atTop (𝓝 (sideJump X a t)) := by
  rcases eq_or_ne t 0 with rfl | h0
  · refine tendsto_const_nhds.congr fun n => ?_
    rw [show l n 0 = 0 from (l n).map_bot, jump_zero, jump_zero]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hc.2 (ε / 4) (by positivity)] with n hn
  have h1 := (hn t ht).2 a
  have h2 := left_close (Y n) (l n) a (fun s hs => (hn s hs).2 a) (pos_iff_ne_zero.2 h0) ht
  rw [Real.dist_eq, sideJump, sideJump]
  rw [abs_lt] at h1 ⊢; rw [abs_le] at h2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma time_tendsto {X : CornerPath} {Y : ℕ → CornerPath} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {H : ℝ≥0}
    (hc : TimeClose X Y l H) {t : ℝ≥0} (ht : t ≤ H) :
    Tendsto (fun n => l n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  refine Metric.tendsto_nhds.2 fun ε hε => (hc.2 ε hε).mono fun n hn => ?_
  rw [Real.dist_eq]; exact (hn t ht).1

/-- A size which is not the perimeter of a cut. -/
lemma exists_threshold (c : CriticalBranch) {x : ℝ} (hx : 0 < x) : ∃ δ, 0 < δ ∧ δ < x ∧
    ∀ j d, c.exploration.offspring j = some d → d.perimeter ≠ δ := by
  have hC : (range fun j => (c.exploration.offspring j).elim 0 (·.perimeter)).Countable :=
    countable_range _
  obtain ⟨δ, h1, h2⟩ := (hC.dense_compl ℝ).exists_between hx
  exact ⟨δ, h2.1, h2.2, fun j d hj he => h1 ⟨j, by simp [hj, he]⟩⟩

variable (hb : ∀ n, Reg (b n)) (hc : LimitReg c)
include hb hc

/-- The children which converge to a child of the limit are cut at the aligned time. -/
lemma child_aligned {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
    (hT : TimeClose (branchPath c) (fun n => branchPath (b n)) l H)
    {j : ℕ} {d : S05.PinchDisk S05.D} (hj : c.exploration.offspring j = some d) (ht : d.time < H)
    {a : Side} (ha : d.side = toBool a) {k : ℕ → ℕ} {ds : ℕ → S05.PinchDisk S05.D}
    (hk : ∀ᶠ n in atTop, (b n).exploration.offspring (k n) = some (ds n))
    (hd : ChildConverges ds d) :
    ∀ᶠ n in atTop, (ds n).time = l n d.time ∧ (ds n).side = toBool a ∧
      (ds n).perimeter = |sideJump (branchPath (b n)) a (l n d.time)| ∧
      ((ds n).positive = true ↔ 0 < sideJump (branchPath (b n)) a (l n d.time)) ∧
      ((l n d.time : ℝ≥0) : ℝ≥0∞) < (b n).exploration.lifetime := by
  have hp := (hc.alive j d hj).2
  have h1 : ∀ᶠ n in atTop, d.perimeter / 2 ≤ |sideJump (branchPath (b n)) a (ds n).time| := by
    filter_upwards [hk, hd.2.1.eventually (lt_mem_nhds (half_lt_self hp)), hd.2.2.1] with n h1 h2 h3
    rw [← ((hb n).size _ _ a h1 (h3.2.trans ha)).1]; exact h2.le
  filter_upwards [align hT ht hd.1 a (half_pos hp) h1, hk, hd.2.2.1] with n h2 h3 h4
  have h5 : (ds n).time = l n d.time := by rw [← h2, OrderIso.apply_symm_apply]
  have h6 := (hb n).size _ _ a h3 (h4.2.trans ha)
  have h7 := ((hb n).alive _ _ h3).1
  rw [h5] at h6 h7
  exact ⟨h5, h4.2.trans ha, h6.1, h6.2, h7⟩

variable (hl : LocalBranchConverges b c)
include hl

/-- Every cut of the limit is a jump, with its side, size and sign. -/
theorem child_jump {j : ℕ} {d : S05.PinchDisk S05.D} (hj : c.exploration.offspring j = some d) :
    ∃ a, toBool a = d.side ∧ IsJump (branchPath c) (d.time, a) ∧
      d.perimeter = |sideJump (branchPath c) a d.time| ∧
      (d.positive = true ↔ 0 < sideJump (branchPath c) a d.time) := by
  obtain ⟨a, ha⟩ := exists_side d.side
  obtain ⟨hlt, hp⟩ := hc.alive j d hj
  obtain ⟨T', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨H, hH1, hH2, hH⟩ := exists_continuity c.exploration.lengths (ENNReal.coe_lt_coe.1 h1)
  obtain ⟨l, hT⟩ := exists_close hl ((ENNReal.coe_lt_coe.2 hH2).trans h2) hH
  obtain ⟨k, ds, hk, hd⟩ := hl.2.2.2.2.2.1 j d hj
  have h3 := child_aligned hb hc hT hj hH1 ha (.of_forall hk) hd
  have h4 := jump_tendsto hT hH1.le a
  have h5 : d.perimeter = |sideJump (branchPath c) a d.time| :=
    tendsto_nhds_unique (hd.2.1.congr' (h3.mono fun n hn => hn.2.2.1)) h4.abs
  have h6 : sideJump (branchPath c) a d.time ≠ 0 := by
    intro h; rw [h, abs_zero] at h5; exact hp.ne' h5
  refine ⟨a, ha.symm, ⟨?_, hlt, h6⟩, h5, ?_⟩
  · refine pos_iff_ne_zero.2 fun h => h6 ?_
    have h' : d.time = 0 := h
    rw [h']; exact jump_zero _ _
  · rcases lt_or_gt_of_ne h6 with h | h
    · obtain ⟨n, a1, a2, a3⟩ := (h3.and (hd.2.2.1.and (h4.eventually (gt_mem_nhds h)))).exists
      rw [← a2.1, a1.2.2.2.1]
      exact iff_of_false (not_lt.2 (le_of_lt a3)) (not_lt.2 h.le)
    · obtain ⟨n, a1, a2, a3⟩ := (h3.and (hd.2.2.1.and (h4.eventually (lt_mem_nhds h)))).exists
      rw [← a2.1, a1.2.2.2.1]
      exact iff_of_true a3 h

/-- Every jump of the limit has a cut. -/
theorem jump_child {t : ℝ≥0} {a : Side} (hj : IsJump (branchPath c) (t, a)) :
    ∃ j d, c.exploration.offspring j = some d ∧ d.time = t ∧ d.side = toBool a := by
  obtain ⟨h0, hlt, hne⟩ := hj
  simp only at h0 hlt hne
  obtain ⟨T', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨H, hH1, hH2, hH⟩ := exists_continuity c.exploration.lengths (ENNReal.coe_lt_coe.1 h1)
  have hHl : (H : ℝ≥0∞) < c.exploration.lifetime := (ENNReal.coe_lt_coe.2 hH2).trans h2
  obtain ⟨l, hT⟩ := exists_close hl hHl hH
  obtain ⟨δ, hδ, hδ', hδn⟩ := exists_threshold c (abs_pos.2 hne)
  obtain ⟨m, hm, hds⟩ := hl.1 H (h0.trans hH1) hHl hH δ hδ hδn
  have hR : (retainedChildren c H δ).Finite := by
    obtain ⟨n, hn⟩ := hm.exists
    refine hn.finite_iff_finite.2 (((hb n).fin H δ hδ).subset ?_)
    rintro i ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, h3⟩
  -- the child of the approximation at the aligned time
  have hx : ∀ᶠ n in atTop, ∃ i ∈ retainedChildren c H δ, ∃ e,
      (b n).exploration.offspring (m n i) = some e ∧ e.time = l n t ∧ e.side = toBool a := by
    have hv := hc.reg.2.2.2.1 t hlt
    have hvl : Tendsto (fun n => sidePath (branchPath (b n)) .left (l n t)) atTop
        (𝓝 (sidePath (branchPath c) .left t)) :=
      Metric.tendsto_nhds.2 fun ε hε => (hT.2 ε hε).mono fun n hn => by
        rw [Real.dist_eq]; exact (hn t hH1.le).2 .left
    filter_upwards [hm, (jump_tendsto hT hH1.le a).abs.eventually (lt_mem_nhds hδ'),
      hvl.eventually (lt_mem_nhds (show 0 < sidePath (branchPath c) .left t from hv.1))]
      with n h3 h4 h5
    have h6 : ((l n t : ℝ≥0) : ℝ≥0∞) < (b n).exploration.lifetime := by
      by_contra h
      have : sidePath (branchPath (b n)) .left (l n t) = 0 := by
        show ((b n).exploration.lengths.val (l n t)).1 = 0
        rw [(hb n).dead _ h]; rfl
      rw [this] at h5; exact lt_irrefl _ h5
    obtain ⟨e, ⟨⟨k, hk⟩, he1, he2⟩, -⟩ := (hb n).cut (l n t) a h6 (abs_pos.1 (hδ.trans h4))
    have h7 := ((hb n).size k e a hk he2).1
    rw [he1] at h7
    have h8 : k ∈ retainedChildren (b n) H δ := by
      refine ⟨e, hk, ?_, h7 ▸ h4⟩
      rw [he1, ← hT.1 n]; exact (l n).monotone hH1.le
    obtain ⟨i, hi, rfl⟩ := h3.surjOn h8
    exact ⟨i, hi, e, hk, he1, he2⟩
  -- one index serves infinitely many approximations
  obtain ⟨i, hi, hf⟩ : ∃ i ∈ retainedChildren c H δ, ∃ᶠ n in atTop, ∃ e,
      (b n).exploration.offspring (m n i) = some e ∧ e.time = l n t ∧ e.side = toBool a := by
    by_contra h
    have h3 := (hR.eventually_all (l := atTop)).2 fun i hi =>
      not_frequently.1 fun hf => h ⟨i, hi, hf⟩
    obtain ⟨n, h4, i, hi, h5⟩ := (h3.and hx).exists
    exact h4 i hi h5
  obtain ⟨d, hd, -, -⟩ := id hi
  obtain ⟨ds, hk, hcd, -⟩ := hds i hi d hd
  have hf' : ∃ᶠ n in atTop, (ds n).time = l n t ∧ (ds n).side = toBool a := by
    refine (hf.and_eventually hk).mono ?_
    rintro n ⟨⟨e, h3, h4⟩, h5⟩
    rw [h3] at h5
    exact Option.some.inj h5 ▸ h4
  refine ⟨i, d, hd, ?_, ?_⟩
  · exact tendsto_nhds_unique_of_frequently_eq hcd.1 (time_tendsto hT hH1.le)
      (hf'.mono fun n h => h.1)
  · obtain ⟨n, h3, h4⟩ := (hf'.and_eventually hcd.2.2.1).exists
    exact h4.2.symm.trans h3.2

/-- Two cuts of the limit are not made at one time on one side. -/
theorem child_unique {i j : ℕ} {d e : S05.PinchDisk S05.D}
    (hi : c.exploration.offspring i = some d) (hj : c.exploration.offspring j = some e)
    (ht : d.time = e.time) (hs : d.side = e.side) : i = j := by
  obtain ⟨a, ha⟩ := exists_side d.side
  obtain ⟨hlt, hp⟩ := hc.alive i d hi
  have hp' := (hc.alive j e hj).2
  obtain ⟨T', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  obtain ⟨H, hH1, hH2, hH⟩ := exists_continuity c.exploration.lengths (ENNReal.coe_lt_coe.1 h1)
  have hHl : (H : ℝ≥0∞) < c.exploration.lifetime := (ENNReal.coe_lt_coe.2 hH2).trans h2
  obtain ⟨l, hT⟩ := exists_close hl hHl hH
  obtain ⟨δ, hδ, hδ', hδn⟩ := exists_threshold c (lt_min hp hp')
  obtain ⟨m, hm, hds⟩ := hl.1 H ((zero_le).trans_lt hH1) hHl hH δ hδ hδn
  have hiR : i ∈ retainedChildren c H δ := ⟨d, hi, hH1.le, hδ'.trans_le (min_le_left _ _)⟩
  have hjR : j ∈ retainedChildren c H δ :=
    ⟨e, hj, ht ▸ hH1.le, hδ'.trans_le (min_le_right _ _)⟩
  obtain ⟨ds, hk, hcd, -⟩ := hds i hiR d hi
  obtain ⟨es, hk', hce, -⟩ := hds j hjR e hj
  have h3 := child_aligned hb hc hT hi hH1 ha hk hcd
  have h4 := child_aligned hb hc hT hj (ht ▸ hH1) (hs ▸ ha) hk' hce
  obtain ⟨z, hz, hz0⟩ := hc.chart i d hi
  have h5 : ∀ᶠ n in atTop, (ds n).chart z ≠ 0 := by
    filter_upwards [hcd.2.2.2.2 ‖d.chart z‖ (norm_pos_iff.2 hz0)] with n hn h0
    have := hn z hz
    rw [h0, dist_zero_left] at this
    exact lt_irrefl _ this
  obtain ⟨n, h3, h4, h5, h6, h7, h8, h9⟩ :=
    (h3.and (h4.and (h5.and (hm.and (hk.and (hk'.and (hcd.2.1.eventually (lt_mem_nhds hp)))))))).exists
  have hne : sideJump (branchPath (b n)) a (l n d.time) ≠ 0 :=
    abs_pos.1 (h3.2.2.1 ▸ h9)
  have he : ds n = es n := ((hb n).cut _ a h3.2.2.2.2 hne).unique
    ⟨⟨_, h7⟩, h3.1, h3.2.1⟩ ⟨⟨_, h8⟩, h4.1.trans (by rw [ht]), h4.2.1⟩
  exact h6.injOn hiR hjR ((hb n).sep _ _ (ds n) h7 (he ▸ h8) ⟨z, hz, h5⟩)

/-- **The matching passes to the limit.** -/
theorem matched_of_limit : MatchedJumps c := by
  refine ⟨fun n d hd => child_jump hb hc hl hd, fun p hp => ?_⟩
  obtain ⟨j, d, h1, h2, h3⟩ := jump_child hb hc hl (t := p.1) (a := p.2) hp
  refine ⟨j, ⟨d, h1, h2, h3⟩, ?_⟩
  rintro i ⟨e, h4, h5, h6⟩
  exact child_unique hb hc hl h4 h1 (h5.trans h2.symm) (h6.trans h3.symm)

end CriticalFK.P151
