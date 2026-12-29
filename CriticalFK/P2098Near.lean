import CriticalFK.P2012Read
import CriticalFK.P2013Tends

/-! P2098: the near pieces of a sequence of tested samples (`P2012.Gap3`), along an ultrafilter: cut times, slots of the bands. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2098
open I01 S08 S09 P579 P1491 P2012 P2013

/-- A slot of the polygon `u` at a label near one of the two tips of the polygon `b`: its height is not much below the side of `b`, or a side of `b` is short. -/
theorem band_slot {n : ℕ+} {M : ST1.Decorated n} (G : DrawnTrace M) {x u b k : ℕ} {c c' : SideLengths} {q : ℝ}
    (h1 : (c.left : ℤ) = lft G.trace x u) (h2 : (c'.left : ℤ) = lft G.trace x b) (h3 : (c'.right : ℤ) = rgt G.trace x b) (h0 : 1 ≤ k)
    (hk : G.trace.height u - k ∈ G.tipBand b q ∨ G.trace.height u - k + 1 ∈ G.tipBand b q) :
    (c'.get (occOf c k).side : ℝ) - q - 1 ≤ (occOf c k).height ∨ (c'.left : ℝ) ≤ q + 1 ∨ (c'.right : ℝ) ≤ q + 1 := by
  obtain ⟨L, hL, hL'⟩ : ∃ L : ℤ, L ∈ G.tipBand b q ∧ (L = G.trace.height u - k ∨ L = G.trace.height u - k + 1) := by
    rcases hk with hk | hk
    exacts [⟨_, hk, .inl rfl⟩, ⟨_, hk, .inr rfl⟩]
  unfold lft at h1 h2
  unfold rgt at h3
  change |((L - G.trace.path b 0 : ℤ) : ℝ)| ≤ q ∨ |((L - (-G.trace.path b 1 - ((G.trace.perimeter : ℤ) - 1)) : ℤ) : ℝ)| ≤ q at hL
  change L = G.trace.path u 0 - k ∨ L = G.trace.path u 0 - k + 1 at hL'
  have e2 : (c'.left : ℝ) = x - 1 + G.trace.path b 0 := by exact_mod_cast h2
  have e3 : (c'.right : ℝ) = G.trace.perimeter - 1 - x + G.trace.path b 1 := by exact_mod_cast h3
  unfold occOf
  rw [ite_eq_right (by omega : ¬ k = 0)]
  split_ifs with h4
  · have g1 : (c.left : ℤ) + 1 - k ≤ x + L ∧ x + L - 1 ≤ (c.left : ℤ) + 1 - k ∧ 0 ≤ (c.left : ℤ) + 1 - k := by omega
    have r1 : (c.left : ℝ) + 1 - k ≤ x + L := by exact_mod_cast g1.1
    have r2 : (x : ℝ) + L - 1 ≤ (c.left : ℝ) + 1 - k := by exact_mod_cast g1.2.1
    have r3 : (0:ℝ) ≤ (c.left : ℝ) + 1 - k := by exact_mod_cast g1.2.2
    rcases hL with hL | hL
    · left
      have := (abs_le.1 hL).1
      simp only [SideLengths.get]
      rw [Nat.cast_sub h4]; push_cast at this ⊢; linarith
    · right; right
      have := (abs_le.1 hL).2
      push_cast at this; linarith
  · have g1 : (k : ℤ) - (c.left + 2) ≤ -x - L ∧ -x - 1 - L ≤ (k : ℤ) - (c.left + 2) ∧ 0 ≤ (k : ℤ) - (c.left + 2) := by omega
    have r1 : (k : ℝ) - (c.left + 2) ≤ -x - L := by exact_mod_cast g1.1
    have r2 : -(x : ℝ) - 1 - L ≤ (k : ℝ) - (c.left + 2) := by exact_mod_cast g1.2.1
    have r3 : (0:ℝ) ≤ (k : ℝ) - (c.left + 2) := by exact_mod_cast g1.2.2
    rcases hL with hL | hL
    · right; left
      have := (abs_le.1 hL).1
      push_cast at this; linarith
    · left
      have := (abs_le.1 hL).2
      simp only [SideLengths.get]
      rw [Nat.cast_sub (by omega)]; push_cast at this ⊢; linarith

variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}
  (S : Stage red d e ρ w J h τ s X view σ)

section Numbers
include S

theorem recd (n : ℕ) : Rec e (ρ n) (unitPerimeter (ρ n)) (w n).2 := rec_of S.valid (S.tested n)

theorem drew (n : ℕ) : Drew (drawnMain red (w n).2 (J n)) := drew_main (S.joined n)

theorem last_le (n : ℕ) : (w n).2.base + innerCut e (ρ n) < (drawnMain red (w n).2 (J n)).trace.steps.length := by
  have R := recd S n
  exact (Nat.add_le_add_left R.io₂ _).trans_lt R.cut.2

theorem cut_le (n : ℕ) : innerCut e (ρ n) < (w n).2.base := (recd S n).io₁.trans_lt (recd S n).cut.1

theorem flow {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ l, Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l := by
  refine exists_flow S.traced hU S.clock (fun n => ?_) ?_ fun n u hu => (drew S n).fill hu
  · have h1 : 1 < (w n).2.trace.perimeter := one_of fun h0 => by
      have h2 := (recd S n).cut.2
      rw [h0] at h2; exact absurd h2 (Nat.not_lt_zero _)
    exact_mod_cast h1
  · filter_upwards [S.traced.target] with n h1
    exact ⟨h1.1, h1.2, steps_lengths _ (w n).2.main (w n).2.target (w n).2.coins h1.1 h1.2⟩

theorem tau_pos : 0 < τ := by
  have h1 := (Nat.zero_le _).trans_lt (cut_le S 0)
  rw [S.base 0, Nat.floor_pos] at h1
  have h2 := (recd S 0).hr
  have h3 : (0:ℝ) < τ := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  exact_mod_cast h3

theorem eta_pos : 0 < e.regime.eta := S.valid.1.1
end Numbers

variable {U : Ultrafilter ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
  (F : Flow U ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ l)

section Clock
include S F

theorem base_time : Tendsto (fun n => ((w n).2.base : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (at' s τ : ℝ)) :=
  (F.cut_ratio S.clock (tau_pos S)).congr fun n => by rw [S.base n]

theorem first_time : Tendsto (fun n => (((w n).2.base - innerCut e (ρ n) : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U
    (𝓝 (S₁ e τ s : ℝ)) := by
  have hs := S.traced.size_pos
  have q1 : (0:ℝ) < τ := by exact_mod_cast tau_pos S
  have q2 : (0:ℝ) < e.regime.eta := by exact_mod_cast eta_pos S
  have h1 := (base_time S F).sub (F.cut_ratio S.clock (eta_pos S))
  have h2 : Tendsto (fun n => (((w n).2.base - innerCut e (ρ n) : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U
      (𝓝 ((at' s τ : ℝ) - (cutTime s e.regime.eta : ℝ))) := h1.congr fun n => by
    rw [Nat.cast_sub (cut_le S n).le, sub_div]; rfl
  have h3 := ge_of_tendsto h2 (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (P165.time_pos (F.one n)).le)
  have e1 : (at' s τ : ℝ) - (cutTime s e.regime.eta : ℝ) = ((τ - e.regime.eta : ℚ) : ℝ) / s := by
    rw [show (at' s τ : ℝ) = τ / s from Real.coe_toNNReal _ (div_pos q1 hs).le,
      show (cutTime s e.regime.eta : ℝ) = e.regime.eta / s from Real.coe_toNNReal _ (div_pos q2 hs).le]
    push_cast; ring
  rw [e1] at h2 h3
  rwa [show (S₁ e τ s : ℝ) = ((τ - e.regime.eta : ℚ) : ℝ) / s from Real.coe_toNNReal _ h3]

theorem last_time : Tendsto (fun n => (((w n).2.base + innerCut e (ρ n) : ℕ) : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U
    (𝓝 (S₂ e τ s : ℝ)) := by
  have hs := S.traced.size_pos
  have q1 : (0:ℝ) < τ := by exact_mod_cast tau_pos S
  have q2 : (0:ℝ) < e.regime.eta := by exact_mod_cast eta_pos S
  have h1 := (base_time S F).add (F.cut_ratio S.clock (eta_pos S))
  have e1 : (S₂ e τ s : ℝ) = (at' s τ : ℝ) + (cutTime s e.regime.eta : ℝ) := by
    rw [show (at' s τ : ℝ) = τ / s from Real.coe_toNNReal _ (div_pos q1 hs).le,
      show (cutTime s e.regime.eta : ℝ) = e.regime.eta / s from Real.coe_toNNReal _ (div_pos q2 hs).le,
      show (S₂ e τ s : ℝ) = ((τ + e.regime.eta : ℚ) : ℝ) / s from Real.coe_toNNReal _ (by push_cast; positivity)]
    push_cast; ring
  rw [e1]
  exact h1.congr fun n => by push_cast; rw [add_div]; rfl

omit S in
/-- A sequence of steps whose times tend to a time before the end. -/
theorem mid_of {i : ℕ → ℕ} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < X.path.1)
    (hi : Tendsto (fun n => (i n : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (T : ℝ))) :
    ∃ p, Mid U (fun n => drawnMain red (w n).2 (J n)) X.path l i T p := by
  rcases F.mid_or_late i with ⟨t, p, hm⟩ | hL
  · obtain rfl : t = T := NNReal.coe_injective (tendsto_nhds_unique (F.mid_time hm) hi)
    exact ⟨p, hm⟩
  · exact (F.not_late (Eventually.of_forall fun n => le_rfl) hi hT hL).elim

variable (C : Cut e τ s X)
include C

omit F in
theorem base_live : (at' s τ : ℝ≥0∞) < X.path.1 := by
  refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ S.traced.size_pos.le))) C.live
  exact_mod_cast (le_add_of_nonneg_right (eta_pos S).le)

omit F in
theorem mid_high (a : S07.Side) : 10 * DD e s ≤ mid τ s X a := by
  have hb := S.traced.geometry.2.2.1
  have h1 := C.win.bounds hb a
  have h2 := C.lo_lt a
  have h3 : inn₁ e τ s X a ≤ inn₂ e τ s X a := by obtain ⟨r, hr, -⟩ := C.base a; exact hr.1.trans hr.2
  by_cases h : half e = some (a, false)
  · obtain ⟨d, hd, h4⟩ := C.right a (by rw [h]; simp)
    have := P2012.ht_nonneg hb a (r := d) (by linarith [hd.1]); linarith
  · obtain ⟨d, hd, h4⟩ := C.left a h
    have := P2012.ht_nonneg hb a (r := d) (by linarith [hd.1]); linarith

/-- The sides of the polygon at the base tend to the heights at the base. -/
theorem base_side (a : F14.Side) : Tendsto (fun n => len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n a (w n).2.base) U
    (𝓝 (mid τ s X (continuumSide a))) := by
  obtain ⟨p, hp⟩ := mid_of F (base_live S C) (base_time S F)
  have h1 := F.mid_side hp a
  have h2 : stateHeight X.path (continuumSide a) (at' s τ) p = mid τ s X (continuumSide a) := by
    cases p with
    | true => rfl
    | false =>
      have h3 : S07.sideJump X.path (continuumSide a) (at' s τ) = 0 := by
        by_contra h4
        exact S.quiet τ (tau_pos S) (continuumSide a)
          ⟨Real.toNNReal_pos.2 (div_pos (by exact_mod_cast tau_pos S) S.traced.size_pos), base_live S C, h4⟩
      unfold S07.sideJump at h3
      change S07.sideLeft X.path _ _ = S07.sidePath X.path _ _
      linarith
  rwa [h2] at h1

/-- **The bands.** Slots of the polygons number `i n` at labels near the tips of the base tend to labels of the band at the time `T`. -/
theorem band_mid {i : ℕ → ℕ} {T : ℝ≥0} (hT : (T : ℝ≥0∞) < X.path.1) (hT' : ∀ a, bef X.branch a T = aft X.branch a T)
    (hi : Tendsto (fun n => (i n : ℝ) / F05.peelingTime ((drawnMain red (w n).2 (J n)).trace.perimeter)) U (𝓝 (T : ℝ)))
    (hle : ∀ n, i n ≤ (drawnMain red (w n).2 (J n)).trace.steps.length)
    {q : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val}
    (hq : ∀ᶠ n in U, q n ∈ (drawnMain red (w n).2 (J n)).frontier (i n)
      ((drawnMain red (w n).2 (J n)).tipBand (w n).2.base (2 * ((e.regime.v : ℝ) * unitPerimeter (ρ n))))) :
    ∃ z ∈ ⋃ a, band X (mid τ s X) (vv e s) a (bef X.branch a T), Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  obtain ⟨p, hp⟩ := mid_of F hT hi
  have h1 : ∀ n, ∃ k, q n ∈ (drawnMain red (w n).2 (J n)).frontier (i n)
      ((drawnMain red (w n).2 (J n)).tipBand (w n).2.base (2 * ((e.regime.v : ℝ) * unitPerimeter (ρ n)))) →
      (1 ≤ k ∧ k < ((drawnMain red (w n).2 (J n)).state (i n)).filling.1 ∧
        ((drawnMain red (w n).2 (J n)).trace.height (i n) - k ∈ (drawnMain red (w n).2 (J n)).tipBand (w n).2.base (2 * ((e.regime.v : ℝ) * unitPerimeter (ρ n))) ∨
        (drawnMain red (w n).2 (J n)).trace.height (i n) - k + 1 ∈ (drawnMain red (w n).2 (J n)).tipBand (w n).2.base (2 * ((e.regime.v : ℝ) * unitPerimeter (ρ n))))) ∧
      q n ∈ ((drawnMain red (w n).2 (J n)).state (i n)).slotTrace k := fun n => by
    by_cases h2 : q n ∈ (drawnMain red (w n).2 (J n)).frontier (i n)
      ((drawnMain red (w n).2 (J n)).tipBand (w n).2.base (2 * ((e.regime.v : ℝ) * unitPerimeter (ρ n))))
    · obtain ⟨k, hk, h3⟩ := mem_iUnion₂.1 h2; exact ⟨k, fun _ => ⟨hk, h3⟩⟩
    · exact ⟨0, fun h3 => (h2 h3).elim⟩
  choose k hk using h1
  have hk' := hq.mono fun n hn => hk n hn
  obtain ⟨a, z, z0, z1, h2, h3⟩ := F.slot_mid hp (Eventually.of_forall hle) (hk'.mono fun n hn => ⟨hn.1.2.1, hn.2⟩)
  obtain ⟨v0, vD⟩ := S.nums
  have hb := F.label
  have hco : stateCoordinate X.path (continuumSide a) T p = bef X.branch (continuumSide a) T := by
    cases p
    · rfl
    · exact (hT' _).symm
  have hz : mid τ s X (continuumSide a) - 2 * vv e s ≤ z := by
    have hv : 2 * (e.regime.v : ℝ) * (1/s) = 2 * vv e s := by unfold vv; ring
    have g0 : Tendsto (fun n => (2 * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) + 1) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ)) U (𝓝 (2 * vv e s)) := by
      have := (F.unit_ratio.const_mul (2 * (e.regime.v : ℝ))).add (Tendsto.div_atTop (tendsto_const_nhds (x := (1:ℝ))) F.lim)
      rw [hv, add_zero] at this
      exact this.congr fun n => by ring
    have far : ∀ a', ∀ᶠ n in U, (2 * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) + 1) / ((drawnMain red (w n).2 (J n)).trace.perimeter : ℝ) <
        len (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) n a' (w n).2.base := fun a' =>
      g0.eventually_lt (base_side S F C a') (by have := mid_high S C (continuumSide a'); linarith)
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto ((base_side S F C a).sub g0) ?_
    filter_upwards [h3 ε hε, hk', F.lens, far .left, far .right] with n g1 g2 g3 g4 g5
    obtain ⟨c, -, c2, -, c4, c5⟩ := g1
    obtain ⟨c', -, d2, d3, -, d5⟩ := g3 (w n).2.base ((Nat.le_add_right _ _).trans (last_le S n).le)
    have hP := F.pos n
    rw [d5, div_lt_div_iff_of_pos_right hP] at g4 g5
    rcases band_slot (drawnMain red (w n).2 (J n)) c2 d2 d3 g2.1.1 g2.1.2.2 with g6 | g6 | g6
    · rw [c4] at g6
      have g7 := div_le_div_of_nonneg_right g6 hP.le
      rw [d5 a, ← sub_div]
      have := (abs_lt.1 c5).2
      rw [← sub_sub]
      linarith
    · exact absurd g6 (not_le.2 g4)
    · exact absurd g6 (not_le.2 g5)
  refine ⟨_, mem_iUnion.2 ⟨continuumSide a, z, ⟨by linarith, ?_⟩, ?_⟩, h2⟩
  · refine z1.trans (le_of_eq ?_)
    rw [← hco]; exact (P183.height_state hb _ p hT (mid_pos hp)).symm
  · change B X.branch _ _ z = B X.branch _ (stateCoordinate X.path (continuumSide a) T p) z
    rw [hco]
end Clock

end CriticalFK.P2098
