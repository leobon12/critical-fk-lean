import CriticalFK.P1727Slots
import CriticalFK.P1727Limit
import CriticalFK.P1727Late

/-! P1727: at one coupled sample the detached disk of rank `i` is finally fine. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1727
open S48 S08 S07 P660 P909 P1230

/-- Intervals `[A n, B n)` which converge to `[α, β)`, away from the target `u`. -/
structure Arc (k : ℕ → ℕ) (ρ u : ℝ) (A B : ℕ → ℕ) (α β : ℝ) : Prop where
  first : Tendsto (fun n => (A n : ℝ) / k n) atTop (𝓝 α)
  last : Tendsto (fun n => (B n : ℝ) / k n) atTop (𝓝 β)
  mem : 0 ≤ α ∧ β ≤ 1
  long : ∀ n, B n ≤ A n ∨ ρ * k n ≤ (B n : ℝ) - A n
  sep : ρ ≤ |α - u| ∧ ρ ≤ |β - u|

variable {k : ℕ → ℕ} {b : ℕ → SideLengths} {A B : ℕ → ℕ} {ρ u α β : ℝ}

theorem Arc.low (h : Arc k ρ u A B α β) (hk : Tendsto k atTop atTop) (hu : Tendsto (fun n => ((b n).left : ℝ) / k n) atTop (𝓝 u)) (a : F14.Side) :
    Tendsto (fun n => (P1727.low (b n) a (A n) (B n) : ℝ) / k n) atTop (𝓝 (lowLim u a α β)) := by
  cases a
  · exact tendsto_sub (tendsto_add hk 1 hu) h.last
  · exact tendsto_sub h.first (tendsto_add hk 2 hu)

theorem Arc.high (h : Arc k ρ u A B α β) (hk : Tendsto k atTop atTop) (hu : Tendsto (fun n => ((b n).left : ℝ) / k n) atTop (𝓝 u)) (a : F14.Side) :
    Tendsto (fun n => (P1727.high (b n) a (A n) (B n) : ℝ) / k n) atTop (𝓝 (highLim u a α β)) := by
  cases a
  · exact tendsto_sub (tendsto_add hk 1 hu) h.first
  · exact tendsto_sub h.last (tendsto_add hk 2 hu)

/-- If the interval is on the other side or empty, nothing of it is on this side. -/
theorem Arc.empty (h : Arc k ρ u A B α β) (hρ : 0 < ρ) (hk : Tendsto k atTop atTop) (hu : Tendsto (fun n => ((b n).left : ℝ) / k n) atTop (𝓝 u))
    (a : F14.Side) (h0 : highLim u a α β = 0 ∨ lowLim u a α β = highLim u a α β) :
    ∀ᶠ n in atTop, P1727.high (b n) a (A n) (B n) ≤ P1727.low (b n) a (A n) (B n) := by
  have h1 := h.sep
  by_cases hy : highLim u a α β = 0
  · cases a
    · have h2 : u ≤ α := by unfold highLim at hy; have := le_max_left (u - α) 0; dsimp only at hy; linarith
      rw [abs_of_nonneg (by linarith)] at h1
      filter_upwards [less_of hk (tendsto_add hk 1 hu) h.first (by linarith)] with n hn
      dsimp only [P1727.high]; omega
    · have h2 : β ≤ u := by unfold highLim at hy; have := le_max_left (β - u) 0; dsimp only at hy; linarith
      rw [abs_of_nonpos (by linarith : β - u ≤ 0)] at h1
      filter_upwards [less_of hk h.last (tendsto_add hk 2 hu) (by linarith)] with n hn
      dsimp only [P1727.high]; omega
  · have he := h0.resolve_left hy
    have hab : α = β := by
      cases a <;> dsimp only [lowLim, highLim] at he hy
      · rcases max_choice (u - β) 0 with h2 | h2 <;> rcases max_choice (u - α) 0 with h3 | h3 <;> rw [h2, h3] at he <;>
          first | linarith | exact absurd h3 hy | exact absurd (h3.trans he.symm) hy
      · rcases max_choice (α - u) 0 with h2 | h2 <;> rcases max_choice (β - u) 0 with h3 | h3 <;> rw [h2, h3] at he <;>
          first | linarith | exact absurd h3 hy | exact absurd (h3.trans he.symm) hy
    have h2 := h.last.sub h.first
    rw [hab, sub_self] at h2
    filter_upwards [h2.eventually (gt_mem_nhds hρ), hk.eventually_gt_atTop 0] with n h3 h4
    have h5 : (0 : ℝ) < k n := by exact_mod_cast h4
    rw [← sub_div, div_lt_iff₀ h5] at h3
    have h6 : B n ≤ A n := (h.long n).resolve_right (not_le.2 h3)
    cases a <;> dsimp only [P1727.high, P1727.low] <;> omega

variable {q : ℕ → P1193.Word} {v : CornerPath} {t : ℝ≥0} {a : F14.Side} {e j c m : ℕ → ℕ}

/-- One interval at a bridge. -/
theorem share_good (hB : Bridge k q (fun _ => none) none v t a e j c m) (hq : ∀ n, (q n).1 = b n) (h : Arc k ρ u A B α β) (hρ : 0 < ρ)
    (hk : Tendsto k atTop atTop) (hu : Tendsto (fun n => ((b n).left : ℝ) / k n) atTop (𝓝 u)) (hR : CornerRegular v) (hP : Polarity v)
    (hj : IsJump v (t, continuumSide a)) (hneg : sideJump v (continuumSide a) t < 0)
    (h0 : sidePath v .left 0 = u) (h0' : sidePath v .right 0 = 1 - u) (hu1 : 0 < u ∧ u < 1)
    (hx : lowLim u a α β ≠ sidePath v (continuumSide a) 0 → Sep v (continuumSide a) (lowLim u a α β))
    (hy : highLim u a α β ≠ sidePath v (continuumSide a) 0 → Sep v (continuumSide a) (highLim u a α β)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, share (q n) (e n) a (c n) (j n) (A n) (B n) = 0 ∨
      C * k n ≤ share (q n) (e n) a (c n) (j n) (A n) (B n) := by
  have hbd : BddBelow (sidePath v (continuumSide a) '' {r | r < t}) := ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P183.sidePath_nonneg hR _ r⟩
  have hl0 : lowest v (continuumSide a) t ≤ sidePath v (continuumSide a) 0 := csInf_le hbd ⟨0, hj.1, rfl⟩
  have htop : top none v (continuumSide a) t = lowest v (continuumSide a) t := by
    have : room none v (continuumSide a) = sidePath v (continuumSide a) 0 := by
      cases a
      · change sidePath v .left 0 - 0 = _; rw [sub_zero]; rfl
      · change 1 - sidePath v .left 0 = sidePath v .right 0; rw [h0, h0']
    unfold top; rw [this]; exact min_eq_right hl0
  have hc := tendsto_sub hB.length hB.child
  rw [show sideLeft v (continuumSide a) t - |sideJump v (continuumSide a) t| = sidePath v (continuumSide a) t by
    rw [abs_of_neg hneg, sideJump]; ring, max_eq_left (P183.sidePath_nonneg hR _ t)] at hc
  have hm : ∀ n, m n = (P1230.kept (q n).1 (q n).1 (q n).2 (e n)).get a := hB.count
  have hold := hB.old
  rw [htop] at hold
  by_cases hcase : highLim u a α β = 0 ∨ lowLim u a α β = highLim u a α β
  · refine ⟨1, one_pos, (h.empty hρ hk hu a hcase).mono fun n hn => .inl ?_⟩
    unfold share; rw [hq]; omega
  · push Not at hcase
    have hyu : highLim u a α β ≤ sidePath v (continuumSide a) 0 := by
      have := h.mem
      cases a
      · change max (u - α) 0 ≤ sidePath v .left 0; rw [h0]; exact max_le (by linarith) hu1.1.le
      · change max (β - u) 0 ≤ sidePath v .right 0; rw [h0']; exact max_le (by linarith) (by linarith)
    obtain ⟨C, hC, h1⟩ := zero_or_long hk (tendsto_min hold (h.high hk hu a)) (tendsto_max hc (h.low hk hu a))
      (gap_ne hR hP hj hyu hcase.2 hx hy)
    refine ⟨C, hC, h1.mono fun n hn => ?_⟩
    unfold share; rw [hq] at *; rw [← hq, ← hm, hq]; exact hn

/-- All that is needed of the limit path. -/
structure Nice (v : CornerPath) (u : ℝ) (α β : Fin 2 → ℝ) : Prop where
  regular : CornerRegular v
  polar : Polarity v
  rank : v ∈ RankSet
  start : sidePath v .left 0 = u ∧ sidePath v .right 0 = 1 - u
  low : ∀ i a, lowLim u a (α i) (β i) ≠ sidePath v (continuumSide a) 0 → Sep v (continuumSide a) (lowLim u a (α i) (β i))
  high : ∀ i a, highLim u a (α i) (β i) ≠ sidePath v (continuumSide a) 0 → Sep v (continuumSide a) (highLim u a (α i) (β i))

/-- The rank `i` finally exists: else the ranks `i` and `i+1` would be the same disk, but their limit sizes differ. -/
theorem rank_exists {st : ℕ → ℕ → ℕ} (hN : P1230.Near k q v st) (ht : v.1 < ⊤) (hr : v ∈ RankSet) (i : ℕ) :
    ∀ᶠ n in atTop, i < (q n).2.length := by
  have h1 := P910.bySize_rank ht hr i
  have h2 := P910.bySize_rank ht hr (i + 1)
  have hne : jumpSize v (bySize v i) ≠ jumpSize v (bySize v (i + 1)) := fun he => by
    have h3 := h1.2
    rw [he, h2.2] at h3
    omega
  have hε : 0 < |jumpSize v (bySize v i) - jumpSize v (bySize v (i + 1))| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hne))
  filter_upwards [hN.pick_eq ht hr i, hN.pick_eq ht hr (i + 1), hN.sizes h1.1 hε, hN.sizes h2.1 hε] with n g1 g2 g3 g4
  by_contra hn
  have junk : ∀ l, (q n).2.length ≤ l → P909.pick (q n) l = 0 := fun l hl => by
    unfold P909.pick
    rw [List.getElem?_eq_none (by simpa using hl)]; rfl
  rw [← g1, junk i (by omega)] at g3
  rw [← g2, junk (i + 1) (by omega)] at g4
  have h5 := abs_sub_le (jumpSize v (bySize v i)) ((sizeAt (q n) 0 : ℝ) / k n) (jumpSize v (bySize v (i + 1)))
  rw [abs_sub_comm (jumpSize v (bySize v i)) ((sizeAt (q n) 0 : ℝ) / k n)] at h5
  linarith [g3.2, g4.2]

/-- **The disk of rank `i` is finally fine.** -/
theorem fine_eventually {A B : ℕ → Fin 2 → ℕ} {α β : Fin 2 → ℝ} (hq : Coupled k b q v) (hv : Nice v u α β) (hρ : 0 < ρ) (hu1 : 0 < u ∧ u < 1)
    (hu : Tendsto (fun n => ((b n).left : ℝ) / k n) atTop (𝓝 u)) (hu' : Tendsto (fun n => ((b n).right : ℝ) / k n) atTop (𝓝 (1 - u)))
    (hA : ∀ i, Arc k ρ u (fun n => A n i) (fun n => B n i) (α i) (β i)) {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) (i : ℕ) :
    ∀ᶠ n in atTop, P1663.Fine (δ n) (k n) (P1663.arcs (A n) (B n)) i (q n) := by
  obtain ⟨hv1, ⟨st, hN⟩, hS⟩ := hq
  have hk := hN.size
  have ht := hv.regular.2.1
  obtain ⟨⟨t, a'⟩, hj⟩ := Option.isSome_iff_exists.1 (P910.bySize_rank ht hv.rank i).1
  obtain ⟨a, rfl⟩ := side_of a'
  have hJ : IsJump v (t, continuumSide a) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hj⟩
  have hsome : (jumpEnumeration v (bySize v i)).isSome := by rw [hj]; rfl
  set y := jumpSize v (bySize v i) with hy
  have hy0 : 0 < y := P660.jump_pos hsome
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  -- what is kept
  have hkept : ∀ᶠ n in atTop, P1663.kept (q n) (st (bySize v i) n) (P1663.arcs (A n) (B n)) = ∅ ∨
      P1663.Wide (δ n) (sizeAt (q n) (st (bySize v i) n)) (P1663.kept (q n) (st (bySize v i) n) (P1663.arcs (A n) (B n))) := by
    rcases hJ.2.2.lt_or_gt with hneg | hpos
    · have hsides : ∀ s, Tendsto (fun n => ((q n).1.get s : ℝ) / k n) atTop (𝓝 (sidePath v (continuumSide s) 0)) := fun s => by
        simp only [(hv1 _).1]
        cases s
        · change Tendsto _ _ (𝓝 (sidePath v .left 0)); rw [hv.start.1]; exact hu
        · change Tendsto _ _ (𝓝 (sidePath v .right 0)); rw [hv.start.2]; exact hu'
      obtain ⟨j, c, m, hB⟩ := hN.bridge (w := fun _ => none) (s := none) ⟨fun _ _ => rfl, fun p hp => by cases hp⟩ le_rfl hsides
        (by rw [hv.start.1]; exact hu1) (by rw [hv.start.1, hv.start.2]; ring) (P183.sidePath_nonneg hv.regular) hj hneg
      choose C hC h1 using fun l => share_good hB (fun n => (hv1 n).1) (hA l) hρ hk hu hv.regular hv.polar hJ hneg hv.start.1 hv.start.2 hu1
        (hv.low l a) (hv.high l a)
      set J := |sideJump v (continuumSide a) t|
      have hsmall : ∀ l, ∀ᶠ n in atTop, δ n * (J + 1) < C l := fun l => by
        have h2 := hδ.mul_const (J + 1)
        rw [zero_mul] at h2
        exact h2.eventually (gt_mem_nhds (hC l))
      filter_upwards [hB.step, hB.before, hB.size, eventually_all.2 h1, eventually_all.2 hsmall,
        hB.child.eventually (gt_mem_nhds (show J < J + 1 by linarith)), hk.eventually_gt_atTop 0] with n g1 ⟨d, g2, g3⟩ g4 g5 g6 g7 g8
      rw [g4]
      refine kept_wide g1 g2 fun l => (g3.symm ▸ g5 l).imp id fun g9 => le_trans ?_ g9
      have g10 : (0 : ℝ) < k n := by exact_mod_cast g8
      rw [div_lt_iff₀ g10] at g7
      calc δ n * j n ≤ δ n * ((J + 1) * k n) := mul_le_mul_of_nonneg_left g7.le (hδ0 n).le
        _ = δ n * (J + 1) * k n := by ring
        _ ≤ C l * k n := mul_le_mul_of_nonneg_right (g6 l).le g10.le
    · filter_upwards [hN.jump _ t _ hj 1 one_pos] with n ⟨s', c, g1, g2, _, g4, _⟩
      cases s' with
      | face s runs => exact .inl (kept_face g1 _)
      | bridge s j =>
        exfalso
        rw [sign_pos hpos] at g4
        have h1 : ((F14.Step.bridge s j).increment : ℝ) < 0 := by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          simp only [F14.Step.increment]; push_cast; linarith
        rw [sign_neg h1] at g4
        exact absurd g4 (by decide)
  have hsz : ∀ᶠ n in atTop, δ n * (y + 1) < 1 := by
    have h2 := hδ.mul_const (y + 1)
    rw [zero_mul] at h2
    exact h2.eventually (gt_mem_nhds one_pos)
  filter_upwards [hN.pick_eq ht hv.rank i, hN.sizes hsome (show 0 < min (y / 4) 1 by positivity), hkept, hS (y / 4) (by positivity),
    hsz, hδ.eventually (gt_mem_nhds (show 0 < y / 4 by positivity)), hkR.eventually_gt_atTop (8 / y), hk.eventually_gt_atTop 0, rank_exists hN ht hv.rank i]
    with n g1 ⟨g2, g3⟩ g4 g5 g6 g7 g8 g9 g0
  have hk0 : (0 : ℝ) < k n := by exact_mod_cast g9
  rw [div_lt_iff₀ hy0] at g8
  rw [abs_lt] at g3
  have e1 := min_le_left (y / 4) 1
  have e2 := min_le_right (y / 4) 1
  have g10 : 3 / 4 * y * k n < sizeAt (q n) (st (bySize v i) n) := by rw [← lt_div_iff₀ hk0]; linarith [g3.1]
  have g11 : (sizeAt (q n) (st (bySize v i) n) : ℝ) < (y + 1) * k n := by rw [← div_lt_iff₀ hk0]; linarith [g3.2]
  unfold P1663.Fine
  dsimp only
  rw [g1]
  refine ⟨(hv1 n).2, g0, ?_, ?_, ?_, g4⟩
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hv1 n).2
    have := g5 d hd
    have e3 : P1193.survivor (q n) = d.perimeter := by unfold P1193.survivor; rw [hd]; rfl
    rw [e3]
    have : (d.perimeter : ℝ) + 2 < sizeAt (q n) (st (bySize v i) n) := by nlinarith
    exact_mod_cast this
  · nlinarith [hδ0 n, mul_lt_mul_of_pos_right g7 hk0, mul_pos hy0 hk0]
  · have := hδ0 n
    calc δ n * sizeAt (q n) (st (bySize v i) n) ≤ δ n * ((y + 1) * k n) := mul_le_mul_of_nonneg_left g11.le this.le
      _ = δ n * (y + 1) * k n := by ring
      _ ≤ 1 * k n := mul_le_mul_of_nonneg_right g6.le hk0.le
      _ = k n := one_mul _

end CriticalFK.P1727
