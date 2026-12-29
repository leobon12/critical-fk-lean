import CriticalFK.P2064Sight
import CriticalFK.P2064Limit
import CriticalFK.P873Small

/-! P2064: the clauses `others`, `exposed`, `labels`, `late` for a sequence of drawn explorations which are seen (`Sight`) beside one limit. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2064
open S48 I01 P579 P1491 P2011 S03

variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)}

structure Flow (β : S07.Branch S05.D) (size : ℕ → ℝ) (e : ℂ → ST1.Sphere) (G : ∀ n, DrawnTrace (M n)) (x : ℕ → ℕ)
    (h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere) : Prop where
  sight : ∀ ε > 0, ∃ s > 0, ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ᶠ j in atTop, Sight β size e s η ε (G j) (x j) (h j)
  large : Tendsto (fun n => (G n).trace.perimeter) atTop atTop
  steps : Tendsto (fun n => ((G n).trace.steps.length : ℝ) / F05.peelingTime (G n).trace.perimeter) atTop (𝓝 (S07.branchPath β).1.toReal)
  input : S09.LabelInput β
  cont : Continuous (fun z : ℂ => e z)

variable {β : S07.Branch S05.D} {size : ℕ → ℝ} {e : ℂ → ST1.Sphere} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere}

theorem Small.sub {ε : ℝ} {A B : Set ST1.Sphere} (h : I01.Small ε B) (hA : A ⊆ B) : I01.Small ε A := fun p hp q hq => h p (hA hp) q (hA hq)

theorem near_mono {ε δ : ℝ} (h : ε ≤ δ) {k b w v} (H : PathNearLate ε k b w v) : PathNearLate δ k b w v := by
  obtain ⟨⟨t, h1, h2, h3, l, h4, h5⟩, h6⟩ := H
  exact ⟨⟨t, h1, h2.trans_le h, h3.trans_le h, l, fun u hu => ⟨(h4 u hu).1.trans_le h, (h4 u hu).2.trans_le h⟩,
    fun i c hi hc => (h5 i c hi hc).trans_le (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))⟩, h6.trans_le h⟩

theorem size_le (g : F14.Step) : (stepSize g : ℝ) ≤ max (g.child : ℝ) (|(g.increment : ℝ)| + 2) := by
  cases g with
  | bridge s j => exact le_max_left _ _
  | face s runs =>
    simp only [stepSize, F14.Step.child, F14.Step.increment]
    push_cast
    rw [max_comm]
    exact max_le_max le_rfl (by linarith [le_abs_self ((runs.length : ℝ) - 2)])

namespace Flow
variable (F : Flow β size e G x h)
include F

theorem real : Tendsto (fun n => ((G n).trace.perimeter : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp F.large
theorem clock : Tendsto (fun n => F05.peelingTime (G n).trace.perimeter) atTop atTop := P873.peelingTime_atTop.comp F.real
theorem ends : P488.Ends (S07.branchPath β) := ⟨F.input.1.1, F.input.1.2.1, F.input.1.2.2.1⟩
theorem pos : 0 < (S07.branchPath β).1.toReal := ENNReal.toReal_pos F.ends.1.ne' F.ends.2.1.ne

theorem before {t : ℝ≥0} (ht : (t : ℝ) < (S07.branchPath β).1.toReal) : (t : ℝ≥0∞) < (S07.branchPath β).1 := by
  rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_iff_lt_toReal t.2 F.ends.2.1.ne).2 ht

theorem near : P1233.NearWords (fun n => (G n).trace.perimeter) (fun n => (splitAt (G n).trace (x n), wordOf (G n).trace)) (S07.branchPath β) := by
  intro ε hε
  obtain ⟨s, -, η₀, hη₀, H⟩ := F.sight 1 one_pos
  filter_upwards [H (min ε η₀) (lt_min hε hη₀) (min_le_right _ _)] with n hn
  exact near_mono (min_le_left _ _) hn.path

theorem count (n : ℕ) (m : ℝ) (hm : size n < m) :
    ∀ᶠ j in atTop, (wordOf (G j).trace).countP (fun a => decide (m * (G j).trace.perimeter ≤ (a.child : ℝ))) ≤ n := by
  obtain ⟨s, -, η₀, hη₀, H⟩ := F.sight 1 one_pos
  have h1 : 0 < (m - size n) / 2 := by linarith
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  filter_upwards [H (min η₀ (min ((m - size n) / 2) (1 / ((n : ℝ) + 1)))) (lt_min hη₀ (lt_min h1 h2)) (min_le_left _ _)] with j hj
  refine hj.count n ?_ m ?_
  · refine lt_of_lt_of_le (?_ : (n : ℝ) < 1 / (1 / ((n : ℝ) + 1))) (one_div_le_one_div_of_le (lt_min hη₀ (lt_min h1 h2)) ((min_le_right _ _).trans (min_le_right _ _)))
    rw [one_div_one_div]; linarith
  · linarith [(min_le_right η₀ _).trans (min_le_left ((m - size n) / 2) (1 / ((n : ℝ) + 1)))]

theorem others {σ : ℕ → ℕ → ℕ} (hsize : ∀ i, size i = S07.jumpSize (S07.branchPath β) (bySize (S07.branchPath β) i))
    (hR : S07.branchPath β ∈ P660.RankSet)
    (hσ : ∀ m t a, S07.jumpEnumeration (S07.branchPath β) m = some (t, a) → ∀ ε > 0, ∀ᶠ n in atTop,
      JumpNear ε (G n).trace.perimeter (splitAt (G n).trace (x n)) (wordOf (G n).trace) (σ m n) (S07.branchPath β) t a) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset ℕ, (∀ j ∈ S, (S07.jumpEnumeration (S07.branchPath β) j).isSome) ∧ ∀ᶠ n in atTop, ∀ u ≤ (G n).trace.steps.length,
      (∀ j ∈ S, σ j n ≠ u) → (((G n).child u).filling.1 : ℝ) / (G n).trace.perimeter < ε ∧ I01.Small ε (h n '' off (G n) u) := by
  obtain ⟨s, hs, η₀, hη₀, H⟩ := F.sight ε hε
  set τ := (S07.branchPath β).1.toReal with hτ
  have hτ0 : 0 < τ := F.pos
  obtain ⟨S, hS, h1, h2⟩ := small_steps (σ := σ) F.large F.ends F.near hσ hR (fun n m hm => F.count n m (by rw [hsize]; exact hm))
    (show 0 < min ε (s / 2) by positivity)
  refine ⟨S, hS, ?_⟩
  let H₀ : ℝ≥0 := ⟨max (τ - s / 2) (τ / 2), le_max_of_le_right (by positivity)⟩
  have hH : (H₀ : ℝ) < τ := max_lt (by linarith) (by linarith)
  filter_upwards [H (min η₀ ε) (by positivity) (min_le_left _ _), h1, h2 H₀ (F.before hH), F.real.eventually_ge_atTop (4 / s),
    F.clock.eventually_ge_atTop (4 / s), F.steps.eventually (lt_mem_nhds (show τ - s < τ by linarith))] with n g1 g2 g3 g4 g5 g6 u hu hne
  have hs4 : 0 < 4 / s := by positivity
  have hK := hs4.trans_le g4
  have hT := hs4.trans_le g5
  rw [div_le_iff₀ hs] at g4 g5
  rcases hu.lt_or_eq with hu | rfl
  · obtain ⟨g, hg⟩ : ∃ g, (wordOf (G n).trace)[u]? = some g := ⟨_, List.getElem?_eq_getElem (by simpa [wordOf] using hu)⟩
    have k1 := g2 u g hg hne
    refine ⟨?_, ?_⟩
    · rw [g1.child u g hg, div_lt_iff₀ hK]
      exact k1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le)
    · by_cases ht : S08.stepTime (G n).trace.perimeter u ≤ H₀
      · refine g1.off u hu (by linarith) fun g' hg' => ?_
        obtain rfl := Option.some.inj (hg.symm.trans hg')
        have k2 := g3 u g hg ht hne
        have k3 : min ε (s / 2) * (G n).trace.perimeter ≤ s / 2 * (G n).trace.perimeter := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
        refine (size_le g).trans (max_le ?_ ?_) <;> nlinarith
      · refine Small.sub (g1.rest u ?_) (image_mono fun p hp => .inl ⟨u, le_rfl, hu, hp⟩)
        have k2 : τ - s / 2 < ((u : ℝ) + 1) / F05.peelingTime (G n).trace.perimeter := by
          refine (le_max_left (τ - s / 2) (τ / 2)).trans_lt ?_
          exact not_le.1 ht
        rw [lt_div_iff₀ hT] at k2
        nlinarith
  · obtain ⟨k1, k2⟩ := g1.last
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hK]
      exact k1.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le)
    · refine Small.sub (g1.rest _ ((lt_div_iff₀ hT).1 g6).le) (image_mono fun p hp => .inr ⟨_, le_rfl, le_rfl, ?_⟩)
      rcases hp with hp | hp
      · rwa [k2] at hp
      · obtain ⟨c, -, k3, -⟩ := g1.label _ le_rfl
        exact (k3 0).1 hp

theorem exposed (hm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ ((G n).state 0).flags, I01.Small ε (h n '' range (ST1.flagInclusion (M n).1.val t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u < (G n).trace.steps.length, ∀ p ∈ (G n).exposed u,
      ∃ q ∈ ((G n).child u).cell ∪ ((G n).state u).slotTrace 0 ∪ ((G n).state (u+1)).slotTrace 0, dist (h n p) (h n q) < ε := by
  obtain ⟨s, hs, η₀, hη₀, H⟩ := F.sight ε hε
  filter_upwards [H η₀ hη₀ le_rfl, hm ε hε] with n g1 g2 u hu p hp
  rcases hp with (hp | hp) | hp
  · obtain ⟨t, ht, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨k1, q, k2, k3⟩ := g1.ring u hu t ht
    exact ⟨q, .inl (.inl k2), g2 t k1 _ ⟨p, hp, rfl⟩ _ ⟨q, k3, rfl⟩⟩
  · exact ⟨p, .inl (.inr hp), by rw [dist_self]; exact hε⟩
  · exact ⟨p, .inr hp, by rw [dist_self]; exact hε⟩

theorem late {ε : ℝ} (hε : 0 < ε) : ∃ H : ℝ≥0, (H : ℝ≥0∞) < (S07.branchPath β).1 ∧ ∀ᶠ n in atTop, ∀ u ≤ (G n).trace.steps.length,
    (H : ℝ) * F05.peelingTime (G n).trace.perimeter ≤ u → ∀ p ∈ ((G n).state u).cell, dist (h n p) (e (β.parent.chart β.parent.target)) < ε := by
  obtain ⟨s, hs, η₀, hη₀, H⟩ := F.sight (ε / 3) (by positivity)
  set τ := (S07.branchPath β).1.toReal with hτ
  have hτ0 : 0 < τ := F.pos
  obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 (F.cont.continuousAt (x := β.parent.chart β.parent.target)) (ε / 3) (by positivity)
  obtain ⟨δ', hδ', h2⟩ := low_label F.input hδ
  let H₀ : ℝ≥0 := ⟨max (τ - s / 2) (τ / 2), le_max_of_le_right (by positivity)⟩
  have hH : (H₀ : ℝ) < τ := max_lt (by linarith) (by linarith)
  refine ⟨H₀, F.before hH, ?_⟩
  set η := min η₀ (min δ' (min (s / 2) (τ / 2))) with hη
  have hη0 : 0 < η := by positivity
  have e1 : η ≤ s / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e2 : η ≤ τ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have e3 : η ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
  filter_upwards [H η hη0 (min_le_left _ _), F.clock.eventually_ge_atTop (4 / s), F.clock.eventually_gt_atTop 0] with n g1 g2 g3 u hu hl p hp
  rw [div_le_iff₀ hs] at g2
  set T := F05.peelingTime (G n).trace.perimeter
  let l : ℕ := ⌈(τ - s) * T⌉₊
  have hl0 : (l : ℝ) ≤ H₀ * T := by
    rcases le_total ((τ - s) * T) 0 with h0 | h0
    · have : l = 0 := Nat.ceil_eq_zero.2 h0
      rw [this, Nat.cast_zero]; exact mul_nonneg H₀.2 g3.le
    · have h3 : (l : ℝ) ≤ (τ - s) * T + 1 := (Nat.ceil_lt_add_one h0).le
      have h4 : (τ - s / 2) * T ≤ H₀ * T := mul_le_mul_of_nonneg_right (le_max_left _ _) g3.le
      nlinarith
  have hl1 : (l : ℝ) ≤ (τ - η) * T := hl0.trans (mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) g3.le)
  have hl2 : (l : ℝ) ≤ u := hl0.trans hl
  have hl3 : l ≤ u := by exact_mod_cast hl2
  obtain ⟨c, -, k1, k2⟩ := g1.label l (hl3.trans hu)
  obtain ⟨t, post, k, f1, f2, f3, f4, -, f6, -, f8⟩ := k2 hl1 ⟨.left, 0⟩ (Nat.zero_le _)
  obtain ⟨q, hq⟩ := (k1 (occSlot c ⟨.left, 0⟩)).2
  have h3 := f8 q hq
  have h4 := h2 _ t post k f1 f2 f3 f4 (by
    simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg] at f6
    exact (le_abs_self k).trans_lt (f6.trans_le e3))
  have h5 := h1 h4
  have h6 := g1.rest l (Nat.le_ceil _) _ ⟨p, .inr ⟨u, hl3, hu, hp⟩, rfl⟩ _ ⟨q, .inr ⟨l, le_rfl, hl3.trans hu, (k1 _).1 hq⟩, rfl⟩
  have := dist_triangle4 (h n p) (h n q) (e (S09.Bstate β (S08.continuumSide .left) t post k)) (e (β.parent.chart β.parent.target))
  linarith

end Flow
end CriticalFK.P2064
