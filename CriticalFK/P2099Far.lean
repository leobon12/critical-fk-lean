import CriticalFK.P2099

/-! P2099: the three clauses of `P2012.Gap4`: far trunk, detached disks, pinch and survivor; the rim of the whole disk; root and target stay apart. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2099
open I01 P579 P1491 P2012

section Stage
variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {g₀ g₁ m : ℝ}
  {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {q : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val}

/-- First slots of polygons outside of the window tend to far tips. -/
theorem tip_lim (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁)
    (F : P2013.Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l) (hm : m ≤ 10 * DD e s) {u : ℕ → ℕ}
    (hle : ∀ᶠ n in U, u n ≤ (drawnMain red (w n).2 (J n)).trace.steps.length)
    (hu : ∀ t p, P2013.Mid U (fun n => drawnMain red (w n).2 (J n)) X.path l u t p → t ≤ T₁ e τ s ∨ T₂ e τ s ≤ t)
    (hq : ∀ᶠ n in U, q n ∈ ((drawnMain red (w n).2 (J n)).state (u n)).slotTrace 0) :
    ∃ z ∈ farSet e τ s X g₀ g₁ m, Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  have K := S.field C D
  obtain ⟨z, hz, h1⟩ := F.tip_fill (I := fun a => {r | Far X.branch (low e τ s X) (high e τ s X) (mid τ s X) (half e) g₀ g₁ m a r}) hle hq
    (fun t p hp => far_tip K hm (t := t) ⟨hp.1, by unfold P2013.Mid at hp; cases p <;> [exact .inl rfl; exact .inr rfl]⟩ (hu t p hp))
    fun _ => far_end K hm _
  exact ⟨z, .inl hz, h1⟩

/-- Detached disks outside of the window which are not in use tend to far pieces. -/
theorem child_lim (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁)
    (F : P2013.Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l) (hm : m ≤ 10 * DD e s) {u : ℕ → ℕ}
    (hle : ∀ᶠ n in U, u n ≤ (drawnMain red (w n).2 (J n)).trace.steps.length) (hu : Outside U e ρ w u)
    (hA : ∀ᶠ n in U, e.hasHelper = true → u n ≠ ((w n).2.aperture e (ρ n)).step)
    (hq : ∀ᶠ n in U, q n ∈ ((drawnMain red (w n).2 (J n)).child (u n)).cell) :
    ∃ z ∈ farSet e τ s X g₀ g₁ m, Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  rcases F.child_cases hle with ⟨j, c, hc, hj⟩ | hs
  · obtain ⟨z, hz, h1⟩ := F.kid_mid hc (q := q) (by filter_upwards [hq, hj] with n h1 h2; rwa [h2])
    obtain ⟨a, hP⟩ := pc_exists S.traced.geometry hc
    have ht := outside_time S F hu ((F.step_time hc).congr' (hj.mono fun n hn => by rw [hn]))
    obtain ⟨n, h2, h3⟩ := (hA.and hj).exists
    exact ⟨z, .inr (mem_iUnion₂.2 ⟨j, ⟨c, a, hP, ht, not_used S C D (n := n) fun hh => h3 ▸ h2 hh⟩, hz⟩), h1⟩
  · choose q' hq' using fun n => P1491.slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state (u n)) 0
    obtain ⟨z, hz, h1⟩ := tip_lim S C D F hm hle (fun t p hp => outside_time S F hu (F.mid_time hp)) (Eventually.of_forall hq')
    refine ⟨z, hz, h1.congr_dist ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs ε hε, hq] with n h2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact h2 _ h3 _ (hq' n)

/-- The last polygon tends to the target. -/
theorem last_lim (S : Stage red d e ρ w J h τ s X view σ)
    (F : P2013.Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l)
    (hq : ∀ᶠ n in U, q n ∈ (drawnMain red (w n).2 (J n)).last.cell) :
    Tendsto (fun n => h n (q n)) U (𝓝 (view (X.branch.parent.chart X.branch.parent.target))) := by
  have hv : S07.CornerRegular X.path := S.traced.geometry.2.2.1.1
  refine F.late_mid (i := fun n => (drawnMain red (w n).2 (J n)).trace.steps.length) (fun H hH => ?_) (Eventually.of_forall fun n => le_rfl)
    (hq.mono fun n hn => by rwa [(Stage.drew S n).last] at hn)
  have h1 : (H : ℝ) < X.path.1.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hv.2.1.ne).2 hH
    simpa using this
  filter_upwards [F.ultra (S.traced.steps.eventually (lt_mem_nhds h1))] with n hn
  exact ((lt_div_iff₀ (P165.time_pos (F.one n))).1 hn).le

/-- The step of the disk in use is a step. -/
theorem used_lt (S : Stage red d e ρ w J h τ s X view σ) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) :
    ∀ᶠ n in atTop, e.hasHelper = true → ((w n).2.aperture e (ρ n)).step < (w n).2.trace.steps.length := by
  by_cases hh : e.hasHelper = true
  · obtain ⟨j, c, hc, hσ, -⟩ := D.used hh
    filter_upwards [S.traced.jump j c hc.1 1 one_pos] with n hn _
    rw [← hσ]; exact hn.1
  · exact .of_forall fun n h => absurd h hh

/-- The slots at the disk in use. -/
theorem pinch_lim (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁)
    (F : P2013.Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l) (hm : m ≤ 10 * DD e s)
    (hh : e.hasHelper = true) {i : ℕ} (hi : i ≤ 1)
    (hq : ∀ᶠ n in U, q n ∈ ((drawnMain red (w n).2 (J n)).state (((w n).2.aperture e (ρ n)).step + i)).slotTrace 0) :
    ∃ z ∈ farSet e τ s X g₀ g₁ m, Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  obtain ⟨j, c, hc, hσ, -, ht⟩ := used_facts S C D hh
  refine tip_lim S C D F hm (u := fun n => ((w n).2.aperture e (ρ n)).step + i) ?_ (fun t p hp => ?_) hq
  · filter_upwards [F.ultra (used_lt S D)] with n hn
    have := hn hh
    change _ ≤ (w n).2.trace.steps.length; omega
  · have h1 : Tendsto (fun n => (i : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds (P33.tendsto_peelingTime.comp F.lim)
    have h2 := (F.step_time hc.1).add h1
    rw [add_zero] at h2
    have h3 := tendsto_nhds_unique (F.mid_time hp) (h2.congr fun n => by rw [hσ n]; push_cast; rw [add_div])
    rw [NNReal.coe_inj.1 h3]; exact ht

/-! ### The clauses -/

theorem steps_far (S : Stage red d e ρ w J h τ s X view σ) {n u : ℕ} (hu : u ∈ farSteps e (ρ n) (w n).2) :
    u < (drawnMain red (w n).2 (J n)).trace.steps.length := by
  have h1 := (Stage.rec S n).cut
  change u < (w n).2.trace.steps.length
  rcases hu.1 with h | h
  · omega
  · exact h.2

/-- Detached disks and first slots of the far steps. -/
theorem pieces_far (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) (hm : m ≤ 10 * DD e s) :
    Tends (fun n => P2013.pieces (drawnMain red (w n).2 (J n)) (farSteps e (ρ n) (w n).2)) h (view '' farSet e τ s X g₀ g₁ m) := by
  have : ∀ n, Nonempty (ST1.FlagSphere (ST1.representative (J n).sample.1).1.val) := fun n =>
    ⟨(P1491.slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state 0) 0).some⟩
  refine P2013.tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := Stage.flow S hU
  have h1 : ∀ n, ∃ u, q n ∈ P2013.pieces (drawnMain red (w n).2 (J n)) (farSteps e (ρ n) (w n).2) → u ∈ farSteps e (ρ n) (w n).2 ∧
      q n ∈ ((drawnMain red (w n).2 (J n)).child u).cell ∪ ((drawnMain red (w n).2 (J n)).state u).slotTrace 0 ∪
        ((drawnMain red (w n).2 (J n)).state (u+1)).slotTrace 0 := fun n => by
    by_cases h2 : q n ∈ P2013.pieces (drawnMain red (w n).2 (J n)) (farSteps e (ρ n) (w n).2)
    · obtain ⟨u, hu, h3⟩ := mem_iUnion₂.1 h2; exact ⟨u, fun _ => ⟨hu, h3⟩⟩
    · exact ⟨0, fun h3 => (h2 h3).elim⟩
  choose u hu using h1
  have h2 : ∀ᶠ n in U, u n ∈ farSteps e (ρ n) (w n).2 := hq.mono fun n hn => (hu n hn).1
  have h3 := hq.mono fun n hn => (hu n hn).2
  have h4 := h2.mono fun n hn => steps_far (J := J) S hn
  have o : Outside U e ρ w u ∧ Outside U e ρ w fun n => u n + 1 := by
    have h5 := h2.mono fun n hn => hn.1
    rw [Ultrafilter.eventually_or] at h5
    rcases h5 with h5 | h5
    · exact ⟨.inl (h5.mono fun n hn => hn.le), .inl (h5.mono fun n hn => hn)⟩
    · exact ⟨.inr (h5.mono fun n hn => hn.1), .inr (h5.mono fun n hn => hn.1.trans (Nat.le_succ _))⟩
  have fin : (∃ z ∈ farSet e τ s X g₀ g₁ m, Tendsto (fun n => h n (q n)) U (𝓝 (view z))) →
      ∃ z ∈ view '' farSet e τ s X g₀ g₁ m, Tendsto (fun n => h n (q n)) U (𝓝 z) := fun ⟨z, hz, h⟩ => ⟨_, mem_image_of_mem _ hz, h⟩
  simp only [mem_union] at h3
  rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or] at h3
  rcases h3 with (h3 | h3) | h3
  · exact fin (child_lim S C D F hm (h4.mono fun n hn => hn.le) o.1 (h2.mono fun n hn => hn.2) h3)
  · exact fin (tip_lim S C D F hm (h4.mono fun n hn => hn.le) (fun t p hp => outside_time S F o.1 (F.mid_time hp)) h3)
  · exact fin (tip_lim S C D F hm (u := fun n => u n + 1) (h4.mono fun n hn => hn) (fun t p hp => outside_time S F o.2 (F.mid_time hp)) h3)

theorem trunk_far (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) (hm : m ≤ 10 * DD e s) :
    Tends (fun n => (drawnMain red (w n).2 (J n)).trunk (farSteps e (ρ n) (w n).2)) h (view '' farSet e τ s X g₀ g₁ m) := by
  intro ε hε
  filter_upwards [pieces_far S C D hm (ε/2) (by linarith), S.traced.exposed (ε/2) (by linarith)] with n h1 h2 p hp
  obtain ⟨u, hu, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨q, hq, h3⟩ := h2 u (steps_far S hu) p hp
  obtain ⟨z, hz, h4⟩ := h1 q (mem_iUnion₂.2 ⟨u, hu, hq⟩)
  exact ⟨z, hz, (dist_triangle _ _ _).trans_lt (by linarith)⟩

theorem core_far (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) (hm : m ≤ 10 * DD e s) :
    Tends (fun n => closure (farCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n))) h (view '' farSet e τ s X g₀ g₁ m) := by
  have : ∀ n, Nonempty (ST1.FlagSphere (ST1.representative (J n).sample.1).1.val) := fun n =>
    ⟨(P1491.slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state 0) 0).some⟩
  have K := S.field C D
  have t1 : Tends (fun n => (drawnMain red (w n).2 (J n)).last.cell) h (view '' farSet e τ s X g₀ g₁ m) := P2013.tends_of fun U hU q hq => by
    obtain ⟨l, F⟩ := Stage.flow S hU
    refine ⟨_, mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨.right, mem_image_of_mem _ (far_end K hm .right)⟩)), ?_⟩
    rw [show S09.branchPoint X.branch .right (en X.branch .right) = _ from P183.point_end K.lab .right]
    exact last_lim S F hq
  have t2 : Tends (fun n => ((drawnMain red (w n).2 (J n)).state 0).slotTrace 0) h (view '' farSet e τ s X g₀ g₁ m) := P2013.tends_of fun U hU q hq => by
    obtain ⟨l, F⟩ := Stage.flow S hU
    obtain ⟨z, hz, h1⟩ := tip_lim S C D F hm (u := fun _ => 0) (Eventually.of_forall fun n => Nat.zero_le _)
      (fun t p hp => outside_time S F (.inl (Eventually.of_forall fun n => Nat.zero_le _)) (F.mid_time hp)) hq
    exact ⟨_, mem_image_of_mem _ hz, h1⟩
  have t3 : Tends (fun n => if e.hasHelper then ((drawnMain red (w n).2 (J n)).state ((w n).2.aperture e (ρ n)).step).slotTrace 0 ∪
      ((drawnMain red (w n).2 (J n)).state (((w n).2.aperture e (ρ n)).step + 1)).slotTrace 0 else ∅) h (view '' farSet e τ s X g₀ g₁ m) := by
    by_cases hh : e.hasHelper = true
    · simp only [hh, ite_true]
      refine P2013.tends_union ?_ ?_ <;> refine P2013.tends_of fun U hU q hq => ?_ <;> obtain ⟨l, F⟩ := Stage.flow S hU
      · obtain ⟨z, hz, h1⟩ := pinch_lim S C D F hm hh (i := 0) (by omega) hq
        exact ⟨_, mem_image_of_mem _ hz, h1⟩
      · obtain ⟨z, hz, h1⟩ := pinch_lim S C D F hm hh (i := 1) le_rfl hq
        exact ⟨_, mem_image_of_mem _ hz, h1⟩
    · exact P2012.tends_empty fun n => ite_eq_right hh
  have t4 : Tends (fun n => (drawnMain red (w n).2 (J n)).born (farSteps e (ρ n) (w n).2)) h (view '' farSet e τ s X g₀ g₁ m) :=
    P2013.tends_mono (pieces_far S C D hm) (Eventually.of_forall fun n => iUnion₂_mono fun u _ => fun p hp => .inl (.inl hp))
  have t5 : Tends (fun n => farCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n)) h (view '' farSet e τ s X g₀ g₁ m) := by
    refine P2013.tends_mono (P2013.tends_union (P2013.tends_union (P2013.tends_union (trunk_far S C D hm) (P2013.tends_union t4 t1)) t3) t2)
      (Eventually.of_forall fun n => ?_)
    refine union_subset_union_left _ (union_subset_union_left _ (union_subset_union_right _ (union_subset_union_right _ ?_)))
    split_ifs
    exacts [empty_subset _, subset_rfl]
  refine P2013.tends_closure t5 (C := fun n => ((drawnMain red (w n).2 (J n)).state 0).cell) (fun n => ?_) (fun n => P1491.cell_closed _) ?_
  · rw [state_zero]; exact (S.chart n).cont
  filter_upwards [used_lt S D] with n hn
  have G := Stage.drew S n
  have L : ∀ v ≤ (drawnMain red (w n).2 (J n)).trace.steps.length, ((drawnMain red (w n).2 (J n)).state v).slotTrace 0 ⊆
      ((drawnMain red (w n).2 (J n)).state 0).cell := fun v hv => (P1487.slotTrace_cell _ 0).trans (G.nest (Nat.zero_le _) hv)
  refine union_subset (union_subset (union_subset (iUnion₂_subset fun u hu => G.exposed_sub (steps_far S hu))
    (union_subset (iUnion₂_subset fun u hu => G.child_sub (steps_far S hu)) ?_)) ?_) (L 0 (Nat.zero_le _))
  · split_ifs
    · exact empty_subset _
    · rw [G.last]; exact G.nest (Nat.zero_le _) le_rfl
  · change (if e.hasHelper then ((drawnMain red (w n).2 (J n)).state ((w n).2.aperture e (ρ n)).step).slotTrace 0 ∪
      ((drawnMain red (w n).2 (J n)).state (((w n).2.aperture e (ρ n)).step + 1)).slotTrace 0 else (∅ : Set _)) ⊆
        ((drawnMain red (w n).2 (J n)).state 0).cell
    split_ifs with hh
    · exact union_subset (L _ (hn hh).le) (L _ (hn hh))
    · exact empty_subset _

theorem rim_far (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) (hm : m ≤ 10 * DD e s)
    (hk : e.kind ≠ .initialWall) : Tends (fun n => closure ((Coloured.interiorAt red (J n)).cell)ᶜ ∩ (Coloured.interiorAt red (J n)).cell) h
      (view '' farSet e τ s X g₀ g₁ m) := by
  have : ∀ n, Nonempty (ST1.FlagSphere (ST1.representative (J n).sample.1).1.val) := fun n =>
    ⟨(P1491.slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state 0) 0).some⟩
  refine P2013.tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := Stage.flow S hU
  have h1 : ∀ n, ∃ k, q n ∈ closure ((Coloured.interiorAt red (J n)).cell)ᶜ ∩ (Coloured.interiorAt red (J n)).cell →
      k < ((drawnMain red (w n).2 (J n)).state 0).filling.1 ∧ q n ∈ ((drawnMain red (w n).2 (J n)).state 0).slotTrace k := fun n => by
    by_cases h2 : q n ∈ closure ((Coloured.interiorAt red (J n)).cell)ᶜ ∩ (Coloured.interiorAt red (J n)).cell
    · have G := Stage.drew S n
      rw [← state_zero (red := red) (y := (w n).2) (J := J n)] at h2
      obtain ⟨k, hk⟩ := rim_slot (G.drawn.2.1 0 (Nat.zero_le _)).1 (by rw [G.zero]; have := Stage.one S n; omega) h2
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h3 => (h2 h3).elim⟩
  choose k hk' using h1
  obtain ⟨a, r, r0, r1, h2, -⟩ := F.slot_coord F.mid_zero (Eventually.of_forall fun n => Nat.zero_le _) (k := k) (q := q) (hq.mono hk')
  rw [show S09.stateCoordinate X.path (S08.continuumSide a) 0 true = 1 from (P183.no_duration_zero _ _).2] at r1
  exact ⟨_, mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (far_rim S C D hm hk r0 r1)⟩)), h2⟩

/-- The root is not the target. -/
theorem root_target (hg : S48.StepGeometry X) (hR : Rims X) : ∃ a b : ℂ, a ∈ closedBall (0:ℂ) 1 ∧ b ∈ closedBall (0:ℂ) 1 ∧ a ≠ b ∧
    a = X.branch.exploration.geometry.trunk 0 ∧ b = X.branch.parent.chart X.branch.parent.target := by
  have hb : S09.LabelInput X.branch := hg.2.2.1
  have ht : Tip X.branch 0 .right 1 := ⟨by rw [ENNReal.coe_zero]; exact hb.1.1, .inl (P183.no_duration_zero _ _).1.symm⟩
  have h1 := tip_mem hb ht
  have m1 : (1:ℝ) ∈ Icc 0 (en X.branch .right) := ⟨zero_le_one, h1.2.le⟩
  have m2 : en X.branch .right ∈ Icc 0 (en X.branch .right) := ⟨by linarith [h1.2], le_rfl⟩
  have h0 : P2012.ht X.branch .right (en X.branch .right) = 0 := P183.height_end hb.1 _
  refine ⟨_, _, inside hg hR .right m1, inside hg hR .right m2, fun he => ?_, tip_pt hb ht, P183.point_end hb _⟩
  have h2 := tip_pos hb ht
  rcases meet hb hg.2.2.2.1 m1 m2 he with ⟨-, h3⟩ | ⟨h3, -⟩ | ⟨t, p, q, -, hq, -, h4⟩
  · have := h3.2.2.1; linarith
  · linarith
  · have := tip_pos hb hq
    have := h4.2.2.1; linarith

theorem spread_far (S : Stage red d e ρ w J h τ s X view σ) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) :
    Spread (fun n => closure (farMain red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n)) ∩ (Coloured.interiorAt red (J n)).cell) h := by
  obtain ⟨a, b, ha, hb, hab, ea, eb⟩ := root_target S.traced.geometry S.rims
  choose p hp using fun n => P1491.slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state 0) 0
  choose q hq using fun n => P1491.slotTrace_nonempty (drawnMain red (w n).2 (J n)).last 0
  have l1 : Tendsto (fun n => h n (p n)) atTop (𝓝 (view a)) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨l, F⟩ := Stage.flow S hU
    rw [ea]; exact F.tip_mid F.mid_zero (Eventually.of_forall fun n => Nat.zero_le _) (Eventually.of_forall hp)
  have l2 : Tendsto (fun n => h n (q n)) atTop (𝓝 (view b)) := by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
    obtain ⟨l, F⟩ := Stage.flow S hU
    rw [eb]; exact last_lim S F (Eventually.of_forall fun n => P1487.slotTrace_cell _ 0 (hq n))
  have h1 : 0 < dist (view a) (view b) := dist_pos.2 fun he => hab (S.traced.disc.inj ha hb he)
  refine ⟨dist (view a) (view b) / 2, half_pos h1, ?_⟩
  filter_upwards [(l1.dist l2).eventually (lt_mem_nhds (half_lt_self h1)), used_lt S D] with n h2 h3
  have G := Stage.drew S n
  have c := (Stage.rec S n).cut.1
  refine ⟨p n, ⟨subset_closure ?_, ?_⟩, q n, ⟨subset_closure ?_, ?_⟩, h2.le⟩
  · by_cases hA : e.hasHelper = true ∧ ((w n).2.aperture e (ρ n)).step = 0
    · refine .inl (.inl (.inr ?_))
      change p n ∈ if e.hasHelper then _ else _
      rw [ite_eq_left hA.1]
      left
      rw [hA.2]; exact hp n
    · refine .inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨0, ⟨.inl (Nat.sub_pos_of_lt c), fun hh h0 => hA ⟨hh, h0.symm⟩⟩, .inl (.inr (hp n))⟩))))
  · rw [← state_zero (y := (w n).2)]; exact P1487.slotTrace_cell _ 0 (hp n)
  · refine .inl (.inl (.inl (.inr (.inr ?_))))
    rw [ite_eq_right fun hh => (h3 hh.1).ne hh.2]
    exact P1487.slotTrace_cell _ 0 (hq n)
  · rw [← state_zero (y := (w n).2)]
    exact G.nest (Nat.zero_le _) le_rfl (G.last ▸ P1487.slotTrace_cell _ 0 (hq n))
end Stage

/-- **The far pieces** (`P2012.Gap4`). -/
theorem Gap4_of : CriticalFK.P2012.Gap4 := by
  intro red d e ρ w J h τ s X view σ g₀ g₁ S C D
  have hm : DD e s - vv e s ≤ 10 * DD e s := by linarith [S.nums.1, S.nums.2]
  exact ⟨core_far S C D hm, rim_far S C D hm, spread_far S D⟩

end CriticalFK.P2099
#print axioms CriticalFK.P2099.Gap4_of
