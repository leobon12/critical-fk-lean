import CriticalFK.P2098Near

/-! P2098: `P2012.Gap3`: trunk and detached disks of the gap and the bands at the inner cuts tend to `nearSet` and do not shrink to a point. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2098
open I01 S08 S09 P579 P1491 P2012 P2013

variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}
  (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X)

/-- The positions between the inner cuts. -/
def gapPart (e : PassageCase) (τ : ℚ) (s : ℝ) (X : S48.StepData) (a : S07.Side) : Set ℝ := Icc (inn₁ e τ s X a) (inn₂ e τ s X a)

include C in
theorem fill_near : fill X (gapPart e τ s X) ⊆ nearSet e τ s X := by
  refine subset_union_of_subset_left (union_subset_union_right _ (biUnion_subset_biUnion_left ?_)) _
  rintro j ⟨c, a, hc, hJ, hs⟩
  have b := P183.before_le_after X.path a c.time
  have h1 := (hs (left_mem_Icc.2 b)).1
  have h2 := (hs (right_mem_Icc.2 b)).2
  refine ⟨c, a, ⟨hc, hJ⟩, ?_, ?_⟩
  · by_contra hcon
    have h3 := P183.after_lt_before X.path a (not_le.1 hcon)
    change S07.contourBefore X.path a (S₁ e τ s) ≤ _ at h1
    linarith
  · by_contra hcon
    have h3 := P183.after_lt_before X.path a (not_le.1 hcon)
    rw [C.last a] at h2
    change _ ≤ S07.contourAfter X.path a (S₂ e τ s) at h2
    linarith

include S in
theorem gap_lt {n u : ℕ} (hu : u ∈ gapSteps e (ρ n) (w n).2) : u < (drawnMain red (w n).2 (J n)).trace.steps.length :=
  (mem_Ico.1 hu).2.trans (last_le S n)

theorem points (_ : Stage red d e ρ w J h τ s X view σ) (n : ℕ) : Nonempty (ST1.FlagSphere (ST1.representative (J n).sample.1).1.val) :=
  ⟨(slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state 0) 0).some⟩

include S C in
/-- Detached disks and first slots of the gap. -/
theorem pieces_tends : Tends (fun n => pieces (drawnMain red (w n).2 (J n)) (gapSteps e (ρ n) (w n).2)) h (view '' nearSet e τ s X) := by
  have := points S
  refine tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := flow S hU
  have h1 : ∀ n, ∃ u, q n ∈ pieces (drawnMain red (w n).2 (J n)) (gapSteps e (ρ n) (w n).2) → u ∈ gapSteps e (ρ n) (w n).2 ∧
      q n ∈ ((drawnMain red (w n).2 (J n)).child u).cell ∪ ((drawnMain red (w n).2 (J n)).state u).slotTrace 0 ∪
        ((drawnMain red (w n).2 (J n)).state (u+1)).slotTrace 0 := fun n => by
    by_cases h2 : q n ∈ pieces (drawnMain red (w n).2 (J n)) (gapSteps e (ρ n) (w n).2)
    · obtain ⟨u, hu, h3⟩ := mem_iUnion₂.1 h2; exact ⟨u, fun _ => ⟨hu, h3⟩⟩
    · exact ⟨0, fun h3 => (h2 h3).elim⟩
  choose u hu using h1
  have h2 : ∀ᶠ n in U, u n ∈ gapSteps e (ρ n) (w n).2 := hq.mono fun n hn => (hu n hn).1
  have h3 := hq.mono fun n hn => (hu n hn).2
  have h4 : ∀ᶠ n in U, u n < (drawnMain red (w n).2 (J n)).trace.steps.length := h2.mono fun n hn => gap_lt S hn
  have t1 := first_time S F
  have t2 := last_time S F
  have hl : ∀ a, S07.contourAfter X.path a (S₂ e τ s) = S07.contourBefore X.path a (S₂ e τ s) := fun a => (C.last a).symm
  have key : ∀ v : ℕ → ℕ, (∀ᶠ n in U, (w n).2.base - innerCut e (ρ n) ≤ v n ∧ v n ≤ (w n).2.base + innerCut e (ρ n)) →
      (∀ t p, Mid U (fun n => drawnMain red (w n).2 (J n)) X.path l v t p → stateCoordinate X.path .right t p ∈ gapPart e τ s X .right) ∧
        (Late U (fun n => drawnMain red (w n).2 (J n)) X.path v → S07.contourEnd X.path .right ∈ gapPart e τ s X .right) := fun v hv =>
    ⟨fun t p hm => ⟨F.mid_ge hm (hv.mono fun n hn => hn.1) t1 _, F.mid_le hm (hv.mono fun n hn => hn.2) t2 hl _⟩,
      fun hL => (F.not_late (hv.mono fun n hn => hn.2) t2 C.live hL).elim⟩
  obtain ⟨a1, a2⟩ := key u (h2.mono fun n hn => ⟨(mem_Ico.1 hn).1, (mem_Ico.1 hn).2.le⟩)
  obtain ⟨b1, b2⟩ := key (fun n => u n + 1) (h2.mono fun n hn => ⟨(mem_Ico.1 hn).1.trans (Nat.le_succ _), (mem_Ico.1 hn).2⟩)
  simp only [mem_union] at h3
  rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or] at h3
  rcases h3 with (h3 | h3) | h3
  · obtain ⟨z, hz, h5⟩ := F.child_fill (I := gapPart e τ s X) (h4.mono fun n hn => hn.le) h3 a1 a2 fun j c a hc hJ hj => by
      have g1 := F.step_time hc
      have g2 : S₁ e τ s ≤ c.time := NNReal.coe_le_coe.1 <| le_of_tendsto_of_tendsto t1 g1 <| by
        filter_upwards [h2, hj] with n k1 k2
        rw [k2]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.1 k1).1) (P165.time_pos (F.one n)).le
      have g3 : c.time ≤ S₂ e τ s := NNReal.coe_le_coe.1 <| le_of_tendsto_of_tendsto g1 t2 <| by
        filter_upwards [h2, hj] with n k1 k2
        rw [k2]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_Ico.1 k1).2.le) (P165.time_pos (F.one n)).le
      refine Icc_subset_Icc ?_ ?_
      · change S07.contourBefore X.path a _ ≤ _
        rcases g2.lt_or_eq with g | g
        · exact (P183.before_le_after _ _ _).trans (P183.after_lt_before _ _ g).le
        · rw [g]
      · rw [C.last a]
        change _ ≤ S07.contourAfter X.path a _
        rcases g3.lt_or_eq with g | g
        · exact (P183.after_lt_before _ _ g).le.trans (P183.before_le_after _ _ _)
        · rw [g]
    exact ⟨_, mem_image_of_mem _ (fill_near C hz), h5⟩
  · obtain ⟨z, hz, h5⟩ := F.tip_fill (I := gapPart e τ s X) (h4.mono fun n hn => hn.le) h3 a1 a2
    exact ⟨_, mem_image_of_mem _ (fill_near C (.inl hz)), h5⟩
  · obtain ⟨z, hz, h5⟩ := F.tip_fill (I := gapPart e τ s X) (u := fun n => u n + 1) (h4.mono fun n hn => hn) h3 b1 b2
    exact ⟨_, mem_image_of_mem _ (fill_near C (.inl hz)), h5⟩

include S C in
/-- The trunk of the gap: ring triangles lie near the pieces. -/
theorem trunk_tends : Tends (fun n => (drawnMain red (w n).2 (J n)).trunk (gapSteps e (ρ n) (w n).2)) h (view '' nearSet e τ s X) := by
  intro ε hε
  filter_upwards [pieces_tends S C (ε/2) (by linarith), S.traced.exposed (ε/2) (by linarith)] with n h1 h2 p hp
  obtain ⟨u, hu, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨q, hq, h3⟩ := h2 u (gap_lt S hu) p hp
  obtain ⟨z, hz, h4⟩ := h1 q (mem_iUnion₂.2 ⟨u, hu, hq⟩)
  exact ⟨z, hz, (dist_triangle _ _ _).trans_lt (by linarith)⟩

include S C in
/-- The two bands. -/
theorem bands_tend : Tends (fun n => (passagePieces red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n)).innerFrontierBands) h (view '' nearSet e τ s X) := by
  have := points S
  have hlt : (S₁ e τ s : ℝ≥0∞) < X.path.1 := (ENNReal.coe_lt_coe.2 C.lt).trans C.live
  refine P2013.tends_union ?_ ?_
  · refine tends_of fun U hU q hq => ?_
    obtain ⟨l, F⟩ := flow S hU
    obtain ⟨z, hz, h1⟩ := band_mid S F C hlt C.first (first_time S F) (fun n => ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)).trans (last_le S n).le) hq
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    exact ⟨_, mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨a, .inl ha⟩)), h1⟩
  · refine tends_of fun U hU q hq => ?_
    obtain ⟨l, F⟩ := flow S hU
    obtain ⟨z, hz, h1⟩ := band_mid S F C C.live C.last (last_time S F) (fun n => (last_le S n).le) hq
    obtain ⟨a, ha⟩ := mem_iUnion.1 hz
    exact ⟨_, mem_image_of_mem _ (.inr (mem_iUnion.2 ⟨a, .inr ha⟩)), h1⟩

include S in
theorem core_sub (n : ℕ) : nearCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n) ⊆ (Coloured.interiorAt red (J n)).cell := by
  rw [← P1491.state_zero (y := (w n).2)]
  have D := drew S n
  have hs : ∀ (u) (A : Set ℤ), u ≤ (drawnMain red (w n).2 (J n)).trace.steps.length →
      (drawnMain red (w n).2 (J n)).frontier u A ⊆ ((drawnMain red (w n).2 (J n)).state 0).cell := fun u A hu =>
    iUnion₂_subset fun i _ => (P1487.slotTrace_cell _ i).trans (D.nest (Nat.zero_le u) hu)
  refine union_subset (union_subset (iUnion₂_subset fun u hu => D.exposed_sub (gap_lt S hu)) (iUnion₂_subset fun u hu => D.child_sub (gap_lt S hu)))
    (union_subset (hs _ _ ?_) (hs _ _ (last_le S n).le))
  exact ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)).trans (last_le S n).le

include S in
/-- First slots of steps whose times tend to `T` tend to the tip at the time `T`. -/
theorem tip_lim {i : ℕ → ℕ} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < X.path.1) (hle : ∀ n, i n ≤ (drawnMain red (w n).2 (J n)).trace.steps.length)
    (hi : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
      Tendsto (fun n => (i n : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (T : ℝ)))
    {q : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val} (hq : ∀ n, q n ∈ ((drawnMain red (w n).2 (J n)).state (i n)).slotTrace 0) :
    Tendsto (fun n => h n (q n)) atTop (𝓝 (view (S07.completedTrunk X.branch T))) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨l, F⟩ := flow S hU
  obtain ⟨p, hp⟩ := mid_of F hT (hi U hU)
  rw [S07.completedTrunk_before _ _ hT]
  exact F.tip_mid hp (Eventually.of_forall hle) (Eventually.of_forall hq)

include S C in
/-- The tips at the two inner cuts are different points. -/
theorem core_spread : Spread (fun n => closure (nearCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n))) h := by
  have hg := S.traced.geometry
  have hlt : (S₁ e τ s : ℝ≥0∞) < X.path.1 := (ENNReal.coe_lt_coe.2 C.lt).trans C.live
  choose q hq using fun n => slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state ((w n).2.base - innerCut e (ρ n))) 0
  choose q' hq' using fun n => slotTrace_nonempty ((drawnMain red (w n).2 (J n)).state ((w n).2.base + innerCut e (ρ n))) 0
  have l1 := tip_lim S hlt (fun n => ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)).trans (last_le S n).le)
    (fun U hU => by obtain ⟨l, F⟩ := flow S hU; exact first_time S F) hq
  have l2 := tip_lim S C.live (fun n => (last_le S n).le) (fun U hU => by obtain ⟨l, F⟩ := flow S hU; exact last_time S F) hq'
  have hne : view (S07.completedTrunk X.branch (S₁ e τ s)) ≠ view (S07.completedTrunk X.branch (S₂ e τ s)) := by
    intro h1
    have h2 := S.traced.disc.inj (P2012.trunk_ball (T := P2012.tree X) (ω := none) hg S.rims _)
      (P2012.trunk_ball (T := P2012.tree X) (ω := none) hg S.rims _) h1
    have hm : ∀ {T : ℝ≥0}, (T : ℝ≥0∞) < X.path.1 → T ∈ Icc 0 X.path.1.toNNReal := fun hT =>
      ⟨zero_le, ENNReal.coe_le_coe.1 (hT.le.trans (ENNReal.coe_toNNReal hg.2.2.1.1.2.1.ne).ge)⟩
    exact C.lt.ne (hg.2.2.2.2.1.2 (hm hlt) (hm C.live) h2)
  have h3 := dist_pos.2 hne
  refine ⟨_, half_pos h3, ?_⟩
  have hcut : ∀ᶠ n in atTop, 1 ≤ innerCut e (ρ n) := by
    have := (S.clock.const_mul_atTop (show (0:ℝ) < e.regime.eta by exact_mod_cast eta_pos S)).eventually_ge_atTop 1
    filter_upwards [this] with n hn using Nat.one_le_floor_iff _ |>.2 hn
  filter_upwards [(l1.dist l2).eventually_const_lt (half_lt_self h3), hcut] with n h4 h5
  have h6 := cut_le S n
  refine ⟨q n, subset_closure (.inl (.inl (mem_iUnion₂.2 ⟨(w n).2.base - innerCut e (ρ n), mem_Ico.2 ⟨le_rfl, by omega⟩, .inl (.inr (hq n))⟩))),
    q' n, subset_closure (.inl (.inl (mem_iUnion₂.2 ⟨(w n).2.base + innerCut e (ρ n) - 1, mem_Ico.2 ⟨by omega, by omega⟩, .inr ?_⟩))), h4.le⟩
  rw [show (w n).2.base + innerCut e (ρ n) - 1 + 1 = (w n).2.base + innerCut e (ρ n) by omega]
  exact hq' n

include S C in
theorem core_tends : Tends (fun n => closure (nearCore red e (ρ n) (unitPerimeter (ρ n)) (w n).2 (J n))) h (view '' nearSet e τ s X) := by
  refine tends_closure (C := fun n => (Coloured.interiorAt red (J n)).cell) (P2013.tends_union (P2013.tends_union (trunk_tends S C) ?_) (bands_tend S C))
    (fun n => (S.chart n).cont) (fun n => P1491.cell_closed _) (Eventually.of_forall (core_sub S))
  exact P2013.tends_mono (pieces_tends S C) (Eventually.of_forall fun n => iUnion₂_mono fun u hu => fun p hp => .inl (.inl hp))

/-- **`P2012.Gap3`: the near pieces.** -/
theorem Gap3_of : CriticalFK.P2012.Gap3 := fun _ _ _ _ _ _ _ _ _ _ _ _ S C => ⟨core_tends S C, core_spread S C⟩

end CriticalFK.P2098
#print axioms CriticalFK.P2098.Gap3_of
