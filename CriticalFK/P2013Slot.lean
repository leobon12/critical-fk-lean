import CriticalFK.P2013Time

/-! P2013: limits of the single pieces along an ultrafilter. Slots of small depth tend to the beginning of the contour, slots of the rim of large depth
to the lower rim, first slots and detached disks to the filled part of the contour which contains their times. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2013
open I01 S08 S09 P579 P1491

/-- Distance of the slot number `k` from the first slot of a polygon with `p` slots. -/
def dep (p k : ℕ) : ℝ := min (k:ℝ) (p - k)

theorem slot_up {c : SideLengths} {k : ℕ} (hk : k < c.perimeter) :
    ((occOf c k).height : ℝ) ≤ c.get (occOf c k).side + 1 - dep c.perimeter k := by
  have hp : c.perimeter = c.left + c.right + 2 := rfl
  have hp' : (c.perimeter : ℝ) = c.left + c.right + 2 := by exact_mod_cast hp
  have h1 := min_le_left (k:ℝ) (c.perimeter - k)
  have h2 := min_le_right (k:ℝ) (c.perimeter - k)
  unfold dep occOf
  split_ifs with h3 h4
  · subst h3
    simp only [SideLengths.get]
    rw [Nat.cast_zero] at h1 ⊢; linarith
  · simp only [SideLengths.get]
    rw [Nat.cast_sub h4]; push_cast; linarith
  · simp only [SideLengths.get]
    rw [Nat.cast_sub (by omega)]; push_cast; linarith

theorem slot_low {c : SideLengths} {k : ℕ} {κ : ℝ} (h : dep c.perimeter k ≤ κ) (hl : κ < c.left) (hr : κ < c.right)
    (h0 : 0 ≤ κ) : (c.get (occOf c k).side : ℝ) - κ ≤ (occOf c k).height := by
  have hp : c.perimeter = c.left + c.right + 2 := rfl
  have hp' : (c.perimeter : ℝ) = c.left + c.right + 2 := by exact_mod_cast hp
  unfold dep at h
  unfold occOf
  split_ifs with h3 h4
  · simp only [SideLengths.get]; linarith
  · have h5 : (k:ℝ) ≤ c.left + 1 := by exact_mod_cast h4
    simp only [SideLengths.get]
    rw [Nat.cast_sub h4]; push_cast
    rcases min_le_iff.1 h with h | h <;> linarith
  · have h5 : (c.left:ℝ) + 2 ≤ k := by exact_mod_cast (by omega : c.left + 2 ≤ k)
    simp only [SideLengths.get]
    rw [Nat.cast_sub (by omega)]; push_cast
    rcases min_le_iff.1 h with h | h <;> linarith

variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {U : Ultrafilter ℕ} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {l : ℕ → ℝ≥0 ≃o ℝ≥0}
  {e : PassageCase} {o : ℕ → ℕ} {q : ∀ n, ST1.FlagSphere (M n).1.val}

theorem rims_of (H : Traced ρ G x h s X view σ) : P2012.Rims X := fun j c hc => (H.kid j c hc).2.1

namespace Flow
variable (F : Flow U ρ G x h s X view σ l)
include F

/-- The label of a slot as a point of the contour. -/
theorem slot_coord {i k : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p)
    (hle : ∀ᶠ n in U, i n ≤ (G n).trace.steps.length)
    (hq : ∀ᶠ n in U, k n < ((G n).state (i n)).filling.1 ∧ q n ∈ ((G n).state (i n)).slotTrace (k n)) :
    ∃ (a : F14.Side) (r : ℝ), 0 ≤ r ∧ r ≤ stateCoordinate X.path (continuumSide a) t p ∧
      Tendsto (fun n => h n (q n)) U (𝓝 (view (branchPoint X.branch (continuumSide a) r))) ∧
      ∀ ε > 0, ∀ᶠ n in U, ∃ c, beforeLengths (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace)) (i n) = some c ∧
        (c.left : ℤ) = lft (G n).trace (x n) (i n) ∧ (c.right : ℤ) = rgt (G n).trace (x n) (i n) ∧ (occOf c (k n)).side = a ∧
        |((occOf c (k n)).height : ℝ) / (G n).trace.perimeter - S07.contourHeight X.path (continuumSide a) r| < ε := by
  obtain ⟨a, z, h0, h1, h2, h3⟩ := F.slot_mid hi hle hq
  have hb := F.label
  have hm := P183.coordinate_mem hb (continuumSide a) p hi.1
  have hs := P183.height_state hb (continuumSide a) p hi.1 (mid_pos hi)
  have hr := P183.sSup_mem_choices hb (continuumSide a) (P183.choices_nonempty hb (continuumSide a) (zero_le_one.trans hm.1) hm.2.le h0
    (h1.trans hs.ge))
  refine ⟨a, _, hr.1, hr.2.1, ?_, ?_⟩
  · rw [P183.point_eq_B hb _ hr]; exact h2
  · rw [show S07.contourHeight X.path (continuumSide a) _ = z from hr.2.2.2.1]; exact h3

/-- States before (after) a cut without jump lie before (after) its coordinate. -/
theorem mid_le {i m : ℕ → ℕ} {t τ : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p) (him : ∀ᶠ n in U, i n ≤ m n)
    (hm : Tendsto (fun n => (m n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (τ:ℝ)))
    (hτ : ∀ a, S07.contourAfter X.path a τ = S07.contourBefore X.path a τ) (a : S07.Side) :
    stateCoordinate X.path a t p ≤ S07.contourBefore X.path a τ := by
  have ht : t ≤ τ := by
    refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (F.mid_time hi) hm ?_)
    filter_upwards [him] with n h6
    exact div_le_div_of_nonneg_right (by exact_mod_cast h6) (P165.time_pos (F.one n)).le
  have h1 : stateCoordinate X.path a t p ≤ S07.contourAfter X.path a t := by
    unfold stateCoordinate; split_ifs
    · exact le_rfl
    · exact P183.before_le_after _ _ _
  rcases ht.lt_or_eq with h2 | h2
  · exact h1.trans (P183.after_lt_before _ _ h2).le
  · rw [h2] at h1; rw [h2]; exact h1.trans (hτ _).le

theorem mid_ge {i m : ℕ → ℕ} {t τ : ℝ≥0} {p : Bool} (hi : Mid U G X.path l i t p) (him : ∀ᶠ n in U, m n ≤ i n)
    (hm : Tendsto (fun n => (m n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (τ:ℝ))) (a : S07.Side) :
    S07.contourBefore X.path a τ ≤ stateCoordinate X.path a t p := by
  have ht : τ ≤ t := by
    refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hm (F.mid_time hi) ?_)
    filter_upwards [him] with n h6
    exact div_le_div_of_nonneg_right (by exact_mod_cast h6) (P165.time_pos (F.one n)).le
  have h1 : S07.contourBefore X.path a t ≤ stateCoordinate X.path a t p := by
    unfold stateCoordinate; split_ifs
    · exact P183.before_le_after _ _ _
    · exact le_rfl
  rcases ht.lt_or_eq with h2 | h2
  · exact ((P183.before_le_after _ _ _).trans (P183.after_lt_before _ _ h2).le).trans h1
  · rw [h2]; exact h1

theorem not_late {i m : ℕ → ℕ} {τ : ℝ≥0} (him : ∀ᶠ n in U, i n ≤ m n)
    (hm : Tendsto (fun n => (m n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (τ:ℝ))) (hτ : (τ : ℝ≥0∞) < X.path.1) :
    ¬ Late U G X.path i := by
  intro hL
  obtain ⟨H, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hτ
  have h3 : (τ : ℝ) < H := ENNReal.coe_lt_coe.1 h1
  obtain ⟨n, h4, h5, h6⟩ := ((hm.eventually (gt_mem_nhds h3)).and ((hL H h2).and him)).exists
  rw [div_lt_iff₀ (P165.time_pos (F.one n))] at h4
  have h8 : (i n : ℝ) ≤ m n := by exact_mod_cast h6
  linarith

/-- First slots. -/
theorem tip_fill {I : S07.Side → Set ℝ} {u : ℕ → ℕ} (hle : ∀ᶠ n in U, u n ≤ (G n).trace.steps.length)
    (hq : ∀ᶠ n in U, q n ∈ ((G n).state (u n)).slotTrace 0)
    (hW : ∀ t p, Mid U G X.path l u t p → stateCoordinate X.path .right t p ∈ I .right)
    (hL : Late U G X.path u → S07.contourEnd X.path .right ∈ I .right) :
    ∃ z ∈ skel X I, Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  rcases F.mid_or_late u with ⟨t, p, hm⟩ | hm
  · refine ⟨_, mem_iUnion.2 ⟨.right, mem_image_of_mem _ (hW t p hm)⟩, ?_⟩
    rw [show branchPoint X.branch .right (stateCoordinate X.path .right t p) = _ from P183.point_state F.label .right p hm.1 (mid_pos hm)]
    exact F.tip_mid hm hle hq
  · refine ⟨_, mem_iUnion.2 ⟨.right, mem_image_of_mem _ (hL hm)⟩, ?_⟩
    rw [show branchPoint X.branch .right (S07.contourEnd X.path .right) = _ from P183.point_end F.label .right]
    exact F.late_mid hm hle (hq.mono fun n hn => P1487.slotTrace_cell _ 0 hn)

/-- Detached disks. -/
theorem child_fill {I : S07.Side → Set ℝ} {u : ℕ → ℕ} (hle : ∀ᶠ n in U, u n ≤ (G n).trace.steps.length)
    (hq : ∀ᶠ n in U, q n ∈ ((G n).child (u n)).cell)
    (hW : ∀ t p, Mid U G X.path l u t p → stateCoordinate X.path .right t p ∈ I .right)
    (hL : Late U G X.path u → S07.contourEnd X.path .right ∈ I .right)
    (hJ : ∀ j c a, X.piece j = some c → P489.IsJ X.branch c a → (∀ᶠ n in U, σ j n = u n) →
      Icc (S07.contourBefore X.path a c.time) (S07.contourAfter X.path a c.time) ⊆ I a) :
    ∃ z ∈ P2013.fill X I, Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  rcases F.child_cases hle with ⟨j, c, hc, hj⟩ | hs
  · obtain ⟨z, hz, h1⟩ := F.kid_mid hc (q := q) (by filter_upwards [hq, hj] with n h1 h2; rwa [h2])
    obtain ⟨a, -, hA⟩ := isJ_of F.tr.geometry hc
    exact ⟨z, .inr (mem_iUnion₂.2 ⟨j, ⟨c, a, hc, hA, hJ j c a hc hA hj⟩, hz⟩), h1⟩
  · choose q' hq' using fun n => slotTrace_nonempty ((G n).state (u n)) 0
    obtain ⟨z, hz, h1⟩ := F.tip_fill hle (Eventually.of_forall hq') hW hL
    refine ⟨z, .inl hz, h1.congr_dist ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs ε hε, hq] with n h2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    exact h2 _ h3 _ (hq' n)

variable (hN : ∀ᶠ n in U, Nums e (ρ n) (unitPerimeter (ρ n)) (G n).trace (o n)) (he : e.regime.Valid)
include hN he

omit he in
/-- The sides are long up to the first cut. -/
theorem long_sides : ∀ᶠ n in U, ∀ i ≤ helperInner e (ρ n), ∀ c,
    beforeLengths (splitAt (G n).trace (x n)) (S48.asSequence (wordOf (G n).trace)) i = some c →
    9*(e.regime.D : ℝ)*unitPerimeter (ρ n) - (e.regime.v : ℝ)/5*unitPerimeter (ρ n) < c.left ∧
    9*(e.regime.D : ℝ)*unitPerimeter (ρ n) - (e.regime.v : ℝ)/5*unitPerimeter (ρ n) < c.right := by
  filter_upwards [hN, F.lens] with n h1 h2 i hi c hc
  have hz : ∀ a, (G n).trace.path (0:ℕ) a = 0 := fun a => by simp [SegmentTrace.path]
  obtain ⟨c', h3, h4, h5, -, -⟩ := h2 i ((hi.trans h1.cut).trans h1.long)
  obtain rfl := Option.some.inj (hc.symm.trans h3)
  have o0 := (abs_lt.1 (h1.osc i hi 0)).1
  have o1 := (abs_lt.1 (h1.osc i hi 1)).1
  constructor
  · obtain ⟨j, hj, hd⟩ := h1.dip 0
    obtain ⟨d, -, g4, -, -, -⟩ := h2 j (hj.trans h1.long)
    have g5 : (0:ℝ) ≤ d.left := Nat.cast_nonneg _
    have g6 : (d.left : ℝ) - (G n).trace.path j 0 = c.left - (G n).trace.path i 0 := by
      unfold lft at g4 h4; exact_mod_cast (by omega : (d.left : ℤ) - (G n).trace.path j 0 = c.left - (G n).trace.path i 0)
    linarith
  · obtain ⟨j, hj, hd⟩ := h1.dip 1
    obtain ⟨d, -, -, g4, -, -⟩ := h2 j (hj.trans h1.long)
    have g5 : (0:ℝ) ≤ d.right := Nat.cast_nonneg _
    have g6 : (d.right : ℝ) - (G n).trace.path j 1 = c.right - (G n).trace.path i 1 := by
      unfold rgt at g4 h5; exact_mod_cast (by omega : (d.right : ℤ) - (G n).trace.path j 1 = c.right - (G n).trace.path i 1)
    linarith

variable {τ₂ : ℝ≥0} (C : Cuts X.path (cutTime s e.regime.helperEta) τ₂ ((e.regime.v : ℝ)/s) ((e.regime.D : ℝ)/s)) (hρ : Tendsto ρ atTop atTop)
  (hη : 0 < e.regime.helperEta)
include C hρ hη

theorem slot_shallow {i k : ℕ → ℕ} (hi : ∀ᶠ n in U, i n ≤ helperInner e (ρ n)) {κ : ℝ} (h0 : 0 ≤ κ) (h8 : κ ≤ 8)
    (hq : ∀ᶠ n in U, k n < ((G n).state (i n)).filling.1 ∧ q n ∈ ((G n).state (i n)).slotTrace (k n) ∧
      dep ((G n).state (i n)).filling.1 (k n) ≤ κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n))) :
    ∃ z ∈ skel X (start X.path (cutTime s e.regime.helperEta) ((e.regime.v : ℝ)/s) (κ + 1/5)), Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  have hv : S07.CornerRegular X.path := F.label.1
  obtain ⟨v0, vD, -, -, -⟩ := P1930.reals he
  have hle : ∀ᶠ n in U, i n ≤ (G n).trace.steps.length := by filter_upwards [hi, hN] with n h1 h2 using (h1.trans h2.cut).trans h2.long
  have hcut := F.cut_ratio hρ hη
  rcases F.mid_or_late i with ⟨t, p, hm⟩ | hL
  swap
  · exact (F.not_late hi hcut ((ENNReal.coe_lt_coe.2 C.lt).trans C.live) hL).elim
  obtain ⟨a, r, r0, r1, h1, h2⟩ := F.slot_coord hm hle (hq.mono fun n hn => ⟨hn.1, hn.2.1⟩)
  refine ⟨_, mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨?_, r1.trans (F.mid_le hm hi hcut C.one _)⟩⟩, h1⟩
  by_contra hcon
  have hcon := not_le.1 hcon
  have hlt := hcon.trans (C.lev_lt hv (by linarith) (continuumSide a))
  have e1 : S07.contourHeight X.path (continuumSide a) r = r * S07.sidePath X.path (continuumSide a) 0 := P183.height_le_one _ _ hlt.le
  have e2 := mul_lt_mul_of_pos_right hcon (C.lam hv (continuumSide a))
  rw [C.lev_height hv, ← e1] at e2
  have hc1 : 1 ≤ stateCoordinate X.path (continuumSide a) t p := (P183.coordinate_mem F.label (continuumSide a) p hm.1).1
  have e3 := C.low (continuumSide a) _ hc1 (F.mid_le hm hi hcut C.one _)
  rw [show S07.contourHeight X.path (continuumSide a) (stateCoordinate X.path (continuumSide a) t p) = stateHeight X.path (continuumSide a) t p from
    P183.height_state F.label _ p hm.1 (mid_pos hm)] at e3
  have h5 := (F.mid_side hm a).sub (F.unit_ratio.const_mul (κ * (e.regime.v : ℝ)))
  have h6 : stateHeight X.path (continuumSide a) t p - κ * (e.regime.v : ℝ) * (1/s) ≤ S07.contourHeight X.path (continuumSide a) r := by
    refine le_of_forall_pos_le_add fun ε hε => le_of_tendsto h5 ?_
    filter_upwards [h2 ε hε, hq, hle, F.lens, F.long_sides hN, hi, F.ultra ((unit_tendsto hρ).eventually (eventually_gt_atTop 0))] with n g1 g2 g3 g4 g5 g6 gP
    obtain ⟨c, c1, -, -, c4, c5⟩ := g1
    obtain ⟨c', d1, -, -, d4, d5⟩ := g4 _ g3
    obtain rfl := Option.some.inj (c1.symm.trans d1)
    obtain ⟨l1, l2⟩ := g5 _ g6 _ c1
    have hκ : κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) < 9*(e.regime.D : ℝ)*unitPerimeter (ρ n) - (e.regime.v : ℝ)/5*unitPerimeter (ρ n) := by
      have := mul_le_mul_of_nonneg_right h8 (mul_pos v0 gP).le
      have := mul_lt_mul_of_pos_right vD gP
      nlinarith [mul_pos v0 gP]
    rw [← d4] at g2
    have g7 := slot_low g2.2.2 (hκ.trans l1) (hκ.trans l2) (mul_nonneg h0 (mul_pos v0 gP).le)
    rw [c4] at g7
    have g8 := div_le_div_of_nonneg_right g7 (F.pos n).le
    rw [d5 a, ← mul_div_assoc, ← sub_div]
    have := (abs_lt.1 c5).2
    rw [show κ * (e.regime.v : ℝ) * unitPerimeter (ρ n) = κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) by ring]
    linarith
  have e4 : κ * (e.regime.v : ℝ) * (1/s) = κ * ((e.regime.v : ℝ)/s) := by ring
  rw [e4] at h6
  linarith

omit hN he hρ hη in
theorem slot_deep {k : ℕ → ℕ} {κ : ℝ}
    (hq : ∀ᶠ n in U, k n < ((G n).state 0).filling.1 ∧ q n ∈ ((G n).state 0).slotTrace (k n) ∧
      κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) ≤ dep ((G n).state 0).filling.1 (k n)) :
    ∃ z ∈ skel X (below X.path ((e.regime.v : ℝ)/s) κ), Tendsto (fun n => h n (q n)) U (𝓝 (view z)) := by
  have hv : S07.CornerRegular X.path := F.label.1
  obtain ⟨a, r, r0, r1, h1, h2⟩ := F.slot_coord F.mid_zero (Eventually.of_forall fun n => Nat.zero_le _) (hq.mono fun n hn => ⟨hn.1, hn.2.1⟩)
  rw [show stateCoordinate X.path (continuumSide a) 0 true = 1 from (P183.no_duration_zero _ _).2] at r1
  refine ⟨_, mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨r0, ?_⟩⟩, h1⟩
  have h6 := ((F.side_zero a).add (Tendsto.div_atTop (tendsto_const_nhds (x := (1:ℝ))) F.lim)).sub (F.unit_ratio.const_mul (κ * (e.regime.v : ℝ)))
  have h7 : S07.contourHeight X.path (continuumSide a) r ≤ S07.sidePath X.path (continuumSide a) 0 + 0 - κ * (e.regime.v : ℝ) * (1/s) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [← sub_le_iff_le_add]
    refine ge_of_tendsto h6 ?_
    filter_upwards [h2 ε hε, hq, F.lens] with n g1 g2 g4
    obtain ⟨c, c1, -, -, c4, c5⟩ := g1
    obtain ⟨c', d1, -, -, d4, d5⟩ := g4 0 (Nat.zero_le _)
    obtain rfl := Option.some.inj (c1.symm.trans d1)
    rw [← d4] at g2
    have g7 := slot_up g2.1
    rw [c4] at g7
    have g8 : ((occOf c (k n)).height : ℝ) / (G n).trace.perimeter ≤
        ((c.get a : ℝ) + 1 - κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n))) / (G n).trace.perimeter :=
      div_le_div_of_nonneg_right (by linarith [g2.2.2]) (F.pos n).le
    rw [d5 a, ← mul_div_assoc, ← add_div, ← sub_div]
    have := (abs_lt.1 c5).1
    rw [show κ * (e.regime.v : ℝ) * unitPerimeter (ρ n) = κ * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) by ring]
    linarith
  rw [P183.height_le_one _ _ r1] at h7
  have h8 := C.lev_height hv κ (continuumSide a)
  refine le_of_mul_le_mul_right ?_ (C.lam hv (continuumSide a))
  rw [h8]
  rw [show κ * (e.regime.v : ℝ) * (1/s) = κ * ((e.regime.v : ℝ)/s) by ring] at h7
  linarith

end Flow
end CriticalFK.P2013
