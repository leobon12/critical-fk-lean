import CriticalFK.P966Tight
import CriticalFK.P1153Jump

/-! P966: restarting and stopping a path at converging times is continuous in J1, if the starting time is hit exactly by
close time changes and the stopping time stays before a jump of the limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P966
open S12

/-- The left limit of a path. -/
def lft (x : SidePath) (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2) := Function.leftLim (fun r => x r) t

theorem lft_tendsto (x : SidePath) (t : ℝ≥0) : Tendsto (fun r => x r) (𝓝[<] t) (𝓝 (lft x t)) :=
  tendsto_leftLim_of_tendsto (x.cadlag.2 t)

theorem lft_of_continuous {x : SidePath} {t : ℝ≥0} (h : ContinuousAt (fun r => x r) t) : lft x t = x t := by
  by_cases h0 : 𝓝[<] t = ⊥
  · exact leftLim_eq_of_eq_bot _ h0
  · have : (𝓝[<] t).NeBot := ⟨h0⟩
    exact leftLim_eq_of_tendsto (h.tendsto.mono_left nhdsWithin_le_nhds)

/-- The increments of `x` after the time `s`, stopped just before the time `t`. -/
def cutFun (x : SidePath) (s t u : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
  (if s + u < t then x (s + u) else lft x t) - x s

theorem cut_cadlag (x : SidePath) (s t : ℝ≥0) : IsCadlag (cutFun x s t) := by
  have hs : Continuous fun u : ℝ≥0 => s + u := by fun_prop
  refine ⟨fun u => ?_, fun u => ?_⟩
  · by_cases h : s + u < t
    · have h1 : ∀ᶠ v in 𝓝 u, s + v < t := hs.continuousAt.eventually_lt continuousAt_const h
      have h2 : ContinuousWithinAt (fun v => x (s + v) - x s) (Ioi u) u := by
        refine ((x.cadlag.1 (s + u)).comp hs.continuousWithinAt fun v hv => ?_).sub continuousWithinAt_const
        exact add_lt_add_right hv s
      refine h2.congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds |>.mono fun v hv => ?_) ?_
      · simp [cutFun, hv]
      · simp [cutFun, h]
    · refine (continuousWithinAt_const (b := lft x t - x s)).congr (fun v hv => ?_) ?_
      · have : ¬ s + v < t := fun h' => h ((add_le_add_right (le_of_lt hv) s).trans_lt h')
        simp [cutFun, this]
      · simp [cutFun, h]
  · rcases lt_trichotomy (s + u) t with h | h | h
    · obtain ⟨l, hl⟩ := x.cadlag.2 (s + u)
      refine ⟨l - x s, Tendsto.congr' ?_ ((hl.comp (tendsto_nhdsWithin_iff.2
        ⟨hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)).sub tendsto_const_nhds)⟩
      · filter_upwards [(hs.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds] with v hv
        simp [cutFun, hv]
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact add_lt_add_right hv s
    · refine ⟨lft x t - x s, Tendsto.congr' ?_ (((lft_tendsto x t).comp (tendsto_nhdsWithin_iff.2
        ⟨h ▸ hs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)).sub tendsto_const_nhds)⟩
      · filter_upwards [self_mem_nhdsWithin] with v hv
        have : s + v < t := h ▸ add_lt_add_right hv s
        simp [cutFun, this]
      · filter_upwards [self_mem_nhdsWithin] with v hv
        exact h ▸ add_lt_add_right hv s
    · refine ⟨lft x t - x s, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [(continuousAt_const.eventually_lt hs.continuousAt h).filter_mono nhdsWithin_le_nhds] with v hv
      simp [cutFun, not_lt.2 hv.le]

def cutPath (x : SidePath) (s t : ℝ≥0) : SidePath := ⟨cutFun x s t, cut_cadlag x s t⟩

/-- The increments of a time change after the time `s`. -/
def shiftIso (l : ℝ≥0 ≃o ℝ≥0) (s : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  StrictMono.orderIsoOfSurjective (fun u => l (s + u) - l s)
    (fun u v h => (tsub_lt_tsub_iff_right (l.monotone le_self_add)).2 (l.strictMono (add_lt_add_right h s)))
    (fun y => ⟨l.symm (l s + y) - s, by
      have h : s ≤ l.symm (l s + y) := by rw [← l.le_iff_le, l.apply_symm_apply]; exact le_self_add
      simp only [add_tsub_cancel_of_le h, l.apply_symm_apply, add_tsub_cancel_left]⟩)

theorem shiftIso_apply (l : ℝ≥0 ≃o ℝ≥0) (s u : ℝ≥0) : shiftIso l s u = l (s + u) - l s := rfl

theorem add_shiftIso (l : ℝ≥0 ≃o ℝ≥0) (s u : ℝ≥0) : l s + shiftIso l s u = l (s + u) :=
  add_tsub_cancel_of_le (l.monotone le_self_add)

/-- **Cutting a piece out of converging paths.** -/
theorem cut_tendsto {z W : ℕ → SidePath} {x : SidePath} {A B : ℕ → ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t)
    (hB : Tendsto B atTop (𝓝 t))
    (H : ∀ ε : ℝ, 0 < ε → ∀ T : ℝ≥0, ∀ᶠ j in atTop, ∃ l : ℝ≥0 ≃o ℝ≥0, (∀ u, |(l u : ℝ) - u| ≤ ε) ∧
      (∀ u ≤ T, dist (z j (l u)) (x u) ≤ ε) ∧ l s = A j ∧ (¬ ContinuousAt (fun r => x r) t → B j < l t))
    (hW : ∀ᶠ j in atTop, ∀ u, W j u = z j (min (A j + u) (B j)) - z j (A j)) :
    Tendsto W atTop (𝓝 (cutPath x s t)) := by
  rw [GMCTilings.CadlagPath.tendsto_iff_forall_timeChange]
  intro η hη _
  obtain ⟨ρ, hρ, h1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ≥0, |(r : ℝ) - t| < ρ → (r < t ∨ ContinuousAt (fun r => x r) t) →
      dist (x r) (lft x t) ≤ η / 4 := by
    obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1
      ((lft_tendsto x t) (Metric.closedBall_mem_nhds _ (show 0 < η / 4 by positivity)))
    by_cases hc : ContinuousAt (fun r => x r) t
    · obtain ⟨ρ', hρ', h2⟩ := Metric.continuousAt_iff.1 hc (η / 4) (by positivity)
      refine ⟨ρ', hρ', fun r hr _ => ?_⟩
      rw [lft_of_continuous hc]
      exact (h2 (by rwa [NNReal.dist_eq])).le
    · refine ⟨ρ, hρ, fun r hr h => h1 ⟨?_, h.resolve_right hc⟩⟩
      rwa [Metric.mem_ball, NNReal.dist_eq]
  set ε : ℝ := min (η / 4) (min (ρ / 4) (1 / 2)) with hε
  have hε0 : 0 < ε := by positivity
  have e1 : ε ≤ η / 4 := min_le_left _ _
  have e2 : ε ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [H ε hε0 (t + 1), hW, Metric.tendsto_nhds.1 hB ε hε0] with j ⟨l, l1, l2, l3, l4⟩ hw hb
  rw [NNReal.dist_eq] at hb
  refine ⟨shiftIso l s, fun u => ?_, fun u _ => ?_⟩
  · have a1 : (l s : ℝ) + shiftIso l s u = l (s + u) := by exact_mod_cast add_shiftIso l s u
    have a2 := abs_le.1 (l1 (s + u))
    have a3 := abs_le.1 (l1 s)
    push_cast at a2
    rw [abs_le]
    constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]
  set b := l.symm (B j) with hbd
  have hlb : l b = B j := l.apply_symm_apply _
  have b1 : |(b : ℝ) - t| < ρ := by
    have a1 := abs_le.1 (l1 b)
    have a2 := abs_lt.1 hb
    rw [hlb] at a1
    rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have b2 : b ≤ t + 1 := by
    have a1 := abs_le.1 (l1 b)
    have a2 := abs_lt.1 hb
    rw [hlb] at a1
    rw [← NNReal.coe_le_coe]; push_cast; linarith [a1.1, a2.2]
  have b3 : ¬ ContinuousAt (fun r => x r) t → b < t := fun h => by
    rw [← l.lt_iff_lt, hlb]; exact l4 h
  have key : dist (z j (min (l (s + u)) (B j))) (if s + u < t then x (s + u) else lft x t) ≤ ε + η / 2 := by
    set r := s + u
    rcases le_or_gt (l r) (B j) with h | h
    · have hrb : r ≤ b := by rw [← l.le_iff_le, hlb]; exact h
      rw [min_eq_left h]
      have a1 := l2 r (hrb.trans b2)
      by_cases hr : r < t
      · rw [ite_eq_left hr]; linarith
      · rw [ite_eq_right hr]
        have hc : ContinuousAt (fun r => x r) t := by
          by_contra hc; exact hr (hrb.trans_lt (b3 hc))
        have a2 := h1 r (by
          have q1 : (t : ℝ) ≤ r := not_lt.1 hr
          have q2 : (r : ℝ) ≤ b := hrb
          have q3 := abs_lt.1 b1
          rw [abs_lt]; constructor <;> linarith [q3.2]) (.inr hc)
        exact (dist_triangle _ (x r) _).trans (by linarith)
    · have hrb : b < r := by rw [← l.lt_iff_lt, hlb]; exact h
      rw [min_eq_right h.le, ← hlb]
      have a1 := l2 b b2
      have a2 := h1 b b1 (by
        by_cases hc : ContinuousAt (fun r => x r) t
        · exact .inr hc
        · exact .inl (b3 hc))
      by_cases hr : r < t
      · rw [ite_eq_left hr]
        have a3 := h1 r (by
          have q1 : (r : ℝ) < t := hr
          have q2 : (b : ℝ) < r := hrb
          have q3 := abs_lt.1 b1
          rw [abs_lt]; constructor <;> linarith [q3.1]) (.inl hr)
        rw [dist_comm] at a3
        have := dist_triangle4 (z j (l b)) (x b) (lft x t) (x r)
        linarith
      · rw [ite_eq_right hr]
        exact (dist_triangle _ (x b) _).trans (by linarith)
  have h0 := l2 s (hst.trans le_self_add)
  rw [hw, ← l3, add_shiftIso]
  change dist (z j (min (l (s + u)) (B j)) - z j (l s)) ((if s + u < t then x (s + u) else lft x t) - x s) ≤ η
  exact (dist_sub_sub_le _ _ _ _).trans (by linarith)

/-- A map of the half line which carries `s` to `a` and fixes everything outside of a window of radius `ρ`. -/
theorem local_move {s a ρ : ℝ≥0} (hρ : 0 < ρ) (hs : ρ ≤ s) (h1 : s < a + ρ) (h2 : a < s + ρ) :
    ∃ m : ℝ≥0 ≃o ℝ≥0, m s = a ∧ (∀ r, r + ρ ≤ s → m r = r) ∧ ∀ r, s + ρ ≤ r → m r = r := by
  set p := s - ρ with hp
  have hps : p + ρ = s := tsub_add_cancel_of_le hs
  have hp1 : p ≤ s := tsub_le_self
  have ha : p < a := by
    have : p + ρ < a + ρ := hps ▸ h1
    exact lt_of_add_lt_add_right this
  have hc : 0 < (a - p) / ρ := div_pos (tsub_pos_of_lt ha) hρ
  have hd : 0 < (s + ρ - a) / ρ := div_pos (tsub_pos_of_lt h2) hρ
  have hR : (p : ℝ) + ρ = s := by exact_mod_cast hps
  have hρ' : (ρ : ℝ) ≠ 0 := by exact_mod_cast hρ.ne'
  have ec : (((a - p) / ρ : ℝ≥0) : ℝ) * ρ = a - p := by
    rw [NNReal.coe_div, NNReal.coe_sub ha.le, div_mul_cancel₀ _ hρ']
  have ed : (((s + ρ - a) / ρ : ℝ≥0) : ℝ) * ρ = s + ρ - a := by
    rw [NNReal.coe_div, NNReal.coe_sub h2.le, div_mul_cancel₀ _ hρ']; push_cast; ring
  have haq : a ≤ a + ρ := le_self_add
  let m₁ := GMCTilings.tcIso hp1 hc
  let m₂ := GMCTilings.tcIso haq hd
  have e1 : ∀ r, s ≤ r → m₁ r = a + (r - s) := fun r hr => by
    apply NNReal.coe_injective
    rw [GMCTilings.tcIso_apply, GMCTilings.coe_tcFun_of_ge_right hp1 _ hr, NNReal.coe_add, NNReal.coe_sub hr,
      show ((s : ℝ) - p) = ρ by linarith, ec]
    ring
  have hms : m₁ s = a := by rw [e1 s le_rfl]; simp
  refine ⟨m₁.trans m₂, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · change m₂ (m₁ s) = a
    rw [hms]
    exact GMCTilings.tcFun_of_le_left haq _ le_rfl
  · have hr' : r ≤ p := le_tsub_of_add_le_right hr
    have h3 : m₁ r = r := GMCTilings.tcFun_of_le_left hp1 _ hr'
    change m₂ (m₁ r) = r
    rw [h3]
    exact GMCTilings.tcFun_of_le_left haq _ (hr'.trans ha.le)
  · have hsr : s ≤ r := le_self_add.trans hr
    change m₂ (m₁ r) = r
    have hsr' : (s : ℝ) + ρ ≤ r := by exact_mod_cast hr
    have h3 : a + ρ ≤ m₁ r := by
      rw [e1 r hsr]
      exact add_le_add_right (le_tsub_of_add_le_left hr) a
    apply NNReal.coe_injective
    rw [GMCTilings.tcIso_apply, GMCTilings.coe_tcFun_of_ge_right haq _ h3, e1 r hsr, NNReal.coe_add, NNReal.coe_add,
      NNReal.coe_sub hsr, show ((a : ℝ) + ρ - a) = ρ by ring, ed]
    ring

/-- At a continuity time of the limit a close time change can be corrected so that it hits a given close time exactly.
Nothing changes after the window. -/
theorem repin {x : SidePath} {s : ℝ≥0} (hs : 0 < s) (hc : ContinuousAt (fun r => x r) s) {ε : ℝ} (hε : 0 < ε)
    {q : ℝ≥0} (hq : s < q) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ (z : SidePath) (l : ℝ≥0 ≃o ℝ≥0) (A T : ℝ≥0), s + 1 ≤ T →
      (∀ u, |(l u : ℝ) - u| ≤ δ) → (∀ u ≤ T, dist (z (l u)) (x u) ≤ δ) → |(A : ℝ) - s| ≤ δ →
      ∃ l' : ℝ≥0 ≃o ℝ≥0, (∀ u, |(l' u : ℝ) - u| ≤ ε) ∧ (∀ u ≤ T, dist (z (l' u)) (x u) ≤ ε) ∧ l' s = A ∧
        ∀ r, q ≤ r → l' r = l r := by
  obtain ⟨κ, hκ, h1⟩ := Metric.continuousAt_iff.1 hc (ε / 4) (by positivity)
  have hs' : (0 : ℝ) < s := hs
  have hq' : (0 : ℝ) < q - s := sub_pos.2 hq
  let ρ₀ : ℝ := min (min (κ / 2) (ε / 8)) (min (min s (q - s)) (1 / 2))
  have hρ₀ : 0 < ρ₀ := by positivity
  have r1 : ρ₀ ≤ κ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ₀ ≤ ε / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ₀ ≤ s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have r4 : ρ₀ ≤ q - s := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have r5 : ρ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let ρ : ℝ≥0 := ρ₀.toNNReal
  have hρ : (ρ : ℝ) = ρ₀ := Real.coe_toNNReal _ hρ₀.le
  refine ⟨min (ρ₀ / 4) (ε / 4), by positivity, (min_le_right _ _).trans (by linarith), fun z l A T hT l1 l2 hA => ?_⟩
  set δ := min (ρ₀ / 4) (ε / 4)
  have d1 : δ ≤ ρ₀ / 4 := min_le_left _ _
  have d2 : δ ≤ ε / 4 := min_le_right _ _
  set a := l.symm A with had
  have hla : l a = A := l.apply_symm_apply _
  have ha : |(a : ℝ) - s| ≤ ρ₀ / 2 := by
    have a1 := abs_le.1 (l1 a)
    have a2 := abs_le.1 hA
    rw [hla] at a1
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have ha' := abs_le.1 ha
  obtain ⟨m, m1, m2, m3⟩ := local_move (s := s) (a := a) (ρ := ρ) (by exact_mod_cast hρ.symm ▸ hρ₀)
    (by rw [← NNReal.coe_le_coe, hρ]; exact r3) (by rw [← NNReal.coe_lt_coe, NNReal.coe_add, hρ]; linarith [ha'.1])
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_add, hρ]; linarith [ha'.2])
  have hTr : (s : ℝ) + 1 ≤ T := by exact_mod_cast hT
  -- a moved time and its image lie in the window
  have hin : ∀ u, m u = u ∨ (|(u : ℝ) - s| ≤ ρ₀ ∧ |(m u : ℝ) - s| ≤ ρ₀) := fun u => by
    by_cases k1 : u + ρ ≤ s
    · exact .inl (m2 u k1)
    by_cases k2 : s + ρ ≤ u
    · exact .inl (m3 u k2)
    right
    rw [not_le] at k1 k2
    have hρs : ρ ≤ s := by rw [← NNReal.coe_le_coe, hρ]; exact r3
    have k3 : s - ρ ≤ u := tsub_le_iff_right.2 k1.le
    have k4 : m (s - ρ) = s - ρ := m2 _ (tsub_add_cancel_of_le hρs).le
    have k5 : m (s + ρ) = s + ρ := m3 _ le_rfl
    have k6 := m.monotone k3
    have k7 := m.monotone k2.le
    rw [k4] at k6
    rw [k5] at k7
    rw [← NNReal.coe_le_coe, NNReal.coe_sub hρs, hρ] at k3 k6
    rw [← NNReal.coe_le_coe, NNReal.coe_add, hρ] at k7
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, hρ] at k2
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  refine ⟨m.trans l, fun u => ?_, fun u hu => ?_, ?_, fun r hr => ?_⟩
  · change |(l (m u) : ℝ) - u| ≤ ε
    have a1 := abs_le.1 (l1 (m u))
    rcases hin u with h | ⟨h, h'⟩
    · rw [h] at a1 ⊢
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
    · have a2 := abs_le.1 h
      have a3 := abs_le.1 h'
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · change dist (z (l (m u))) (x u) ≤ ε
    rcases hin u with h | ⟨h, h'⟩
    · rw [h]; exact (l2 u hu).trans (by linarith)
    · have a3 := abs_le.1 h'
      have hmT : m u ≤ T := by rw [← NNReal.coe_le_coe]; linarith [a3.2]
      have b1 := l2 _ hmT
      have b2 : dist (x (m u)) (x s) < ε / 4 := h1 (by rw [NNReal.dist_eq]; linarith)
      have b3 : dist (x u) (x s) < ε / 4 := h1 (by rw [NNReal.dist_eq]; linarith)
      rw [dist_comm] at b3
      have := dist_triangle4 (z (l (m u))) (x (m u)) (x s) (x u)
      linarith
  · change l (m s) = A
    rw [m1, hla]
  · change l (m r) = l r
    have : s + ρ ≤ r := by
      have hr' : (q : ℝ) ≤ r := hr
      rw [← NNReal.coe_le_coe, NNReal.coe_add, hρ]; linarith
    rw [m3 r this]

end CriticalFK.P966
