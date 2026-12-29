import CriticalFK.P1645Finite
import CriticalFK.P1645Tame
import CriticalFK.P1513Pieces

/-! P1645: one caller along the sequence of samples: length of its rim, its target, the step of a designated jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1645
open I01 S08 P965 P1153 P1374 P1513

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- The caller `n` exists from some size on. -/
def Here (p : PrimaryData Ω) (ω : Ω) (n : S12.Address) : Prop := ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c

theorem here_or (g : Ready p ω m) (n : S12.Address) : Here p ω n ∨ ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n = none := by
  by_cases h : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c
  · exact .inl (persist g.base n h)
  · refine .inr ((not_frequently.1 h).mono fun j hj => ?_)
    by_contra h4
    exact hj (Option.ne_none_iff_exists'.mp h4)

theorem Here.not_none (hn : Here p ω n) : ¬ ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n = none := fun h => by
  obtain ⟨j, ⟨c, hc⟩, h0⟩ := (hn.and h).exists
  rw [hc] at h0; cases h0

theorem here_root (g : Ready p ω m) : Here p ω [] ∧ Here p ω [0] :=
  ⟨(g.conv.caller []).mono fun _ ⟨c, hc, _⟩ => ⟨c, hc⟩, (g.conv.caller [0]).mono fun _ ⟨c, hc, _⟩ => ⟨c, hc⟩⟩

/-- The rim has the order of the scale. -/
theorem rim_limit (g : Ready p ω m) (hn : Here p ω n) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 l) := by
  obtain ⟨a, v, -, hf⟩ := follow g.base n hn
  obtain ⟨v, hv, hg⟩ := P964.present g.conv.good a
  have hP := g.base.scale
  have h0 : 0 < tot (path v) 0 := hg.start
  obtain ⟨h1, -⟩ := P873.node_limit hv (g.conv.node a)
  have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
  have hat : ContinuousAt (fun t => path v t) 0 := by
    have hr : ContinuousWithinAt (fun t => path v t) (Ioi 0) 0 := (path v).cadlag.1 0
    have h0 : Ici (0:NNReal) = univ := by ext; simp
    rwa [continuousWithinAt_Ioi_iff_Ici, h0, continuousWithinAt_univ] at hr
  have hpath := P661.tendsto_eval ((hc1.tendsto _).comp h1) hat
  have h0' : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u 0 + u 1) := by fun_prop
  have h3 := (h0'.tendsto _).comp hpath
  have h4 : Tendsto (fun j => 2 / p.scale j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hP
  have h5 := h3.add h4
  rw [add_zero] at h5
  refine ⟨tot (path v) 0, h0, tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h5 ?_ ?_⟩
  all_goals
    filter_upwards [hf, g.conv.caller a, hP.eventually_gt_atTop 1] with j q1 ⟨c, hc, _⟩ q2
    have h7 := P873.node_length hc q2 (pairAreaUnit (p.scale j)) v
    rw [rimLen_eq (q1.trans hc), Int.cast_natCast]
  · exact h7.1
  · exact h7.2

/-- Length and target of the rim from the source and the first side lengths. -/
theorem rim_ev (g : Ready p ω m) (hn : Here p ω n) : ∀ᶠ j in atTop,
    rimLen (p.finite j ω) n = sideLen (p.finite j ω) n 0 .left + sideLen (p.finite j ω) n 0 .right + 2 ∧
      targetAt (p.finite j ω) n = (sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1) % rimLen (p.finite j ω) n := by
  obtain ⟨a, v, -, hf⟩ := follow g.base n hn
  obtain ⟨v, hv, hg⟩ := P964.present g.conv.good a
  filter_upwards [hf, (P872.present_ae (g.conv.node a)).2 v hv hg.life_pos] with j q1 ⟨c, hc, h1⟩
  refine rim_facts (q1.trans hc) (P964.finite_valid hc) ?_
  rw [Option.isSome_iff_ne_none]
  intro h0
  rw [callerTrace, h0] at h1
  exact absurd h1 (by simp)

/-- A designated jump of the caller `n` is the jump of a request at `n`. -/
theorem designated_request {x : PalmSample} {P : ℝ} {i : ℕ} (hd : (designatedStep x P (mosaicRequests h) m n i).isSome) :
    ∃ r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true := by
  unfold designatedStep at hd
  cases hr : (mosaicRequests h)[i]? with
  | none => simp [hr] at hd
  | some r =>
    refine ⟨r, rfl, ?_⟩
    cases r <;> simp only [hr, Option.isSome_none, Bool.false_eq_true] at hd
    all_goals
      split_ifs at hd with hb
      · exact ⟨hb, rfl⟩
      · simp at hd

/-- The jump of an admissible ring request exists. -/
theorem ring_designated (hl : P1311.Legal p ω m h) {i : ℕ} {t} (hc : RingCut h i n t) :
    ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome := by
  rcases hc with ⟨ε, hr, -⟩ | ⟨ε, a, b, hr, -⟩
  all_goals
    filter_upwards [hl.at hr] with j hj
    have h1 := P1311.jump_piece rfl hj
    unfold designatedStep
    simp only [hr, ite_true]
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨k, h2, -⟩ := Option.bind_eq_some_iff.1 hq
    rw [h2]; rfl

/-- **A caller with a rim of the order of the scale is not cut off by the step 0.** So the jump at which it is cut off is designated. -/
theorem born_designated (g : Ready p ω m) {n' : S12.Address} {i : ℕ}
    (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e) :
    ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome := by
  have hn : Here p ω n := hb.mono fun j ⟨z, e, h1, c, hc, _⟩ => ⟨c, hc⟩
  have hn' : Here p ω n' := hb.mono fun j ⟨z, e, h1, c, _, hc⟩ => ⟨_, hc⟩
  obtain ⟨a, v, hv, hf⟩ := follow g.base n hn
  by_contra hno
  have hno : ∃ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i = none :=
    (not_eventually.1 hno).mono fun j hj => by simpa using hj
  obtain ⟨l, hl0, hlim⟩ := rim_limit g hn'
  obtain ⟨δ, hδ, hiso⟩ := isolate v 0 (show 0 < l / 2 / 2 by positivity)
  have hbig := big_near g.base hv (show 0 < l / 2 by positivity) hδ (θ := 0) hiso (I := fun _ => 0) (fun h0 => absurd (G_zero _) h0)
  obtain ⟨j, h1, h2, h3, ⟨z, e, ⟨hz, he⟩, c, hc, hc'⟩, h5, h6⟩ := (hno.and_eventually (hbig.and (hf.and (hb.and
    ((hlim.eventually (lt_mem_nhds (half_lt_self hl0))).and (g.base.scale.eventually_gt_atTop 0)))))).exists
  have h0 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i) = 0 := by simp [requestStep, h1]
  rw [h0] at hz he
  have h7 : (e.child.filling.1 : ℝ) = rimLen (p.finite j ω) n' := by
    rw [rimLen_eq hc', P505.detachedCaller_disk, Int.cast_natCast]
  have h8 : e.child.filling.1 ≤ stepSize e.step := by
    obtain ⟨k1, k2⟩ := step_lengths hz he
    rcases hs : e.step with ⟨s, k⟩ | ⟨s, runs⟩
    · exact (k1 s k hs).le
    · exact (k2 s runs hs).1.le.trans (le_max_right _ _)
  refine (h2 0 e (by rw [← trace_same h3]; exact he) (by simpa using hδ.le) ?_).1 (G_zero _)
  rw [lt_div_iff₀ h6, ← h7] at h5
  exact h5.trans_le (by exact_mod_cast h8)

end CriticalFK.P1645
