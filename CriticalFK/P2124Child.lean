import CriticalFK.P2124Sample

/-! P2124: the disk of a jump of a sweep converges, if the state at the start of the sweep converges and the jump does. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2124
open I01 S03 S08 P564 P656 P1192

/-- All numbers of a bridge disk of a sweep at one sample. -/
def Cut (x : PalmSample) (P δ : ℝ) (g : EntryFrame) (sp : Spot) (r : EntryMode × Option ℕ)
    (ρ W a n t d j : ℕ) (l : ℤ) (u : ℕ → ℕ) : Prop :=
  let p0 := max (outOf t n W sp.side) d
  let α := cutLo a t W p0 l sp.side
  let β := cutHi a t W p0 l sp.side
  let γ := cutShift a t W j l sp.side
  (∃ D : FanCaller (ST1.representative x.2.1.1.1), r = (callerMode x.2.1 D, some j) ∧ D.positive = false ∧ (D.fresh = true ↔ β ≤ α) ∧
    (α < β → 0 ≤ α ∧ β ≤ ρ ∧ 0 ≤ α + γ ∧ β + γ ≤ j ∧ (∀ k, (callerMode x.2.1 D).2.2.1 k = .inr (putAt α β γ j (u k))) ∧ ∀ i < ρ, ∃ k, u k = i)) ∧
  (0 < ρ → ∀ k, poolLabel x g.pool k = (u k : ℝ) / ρ ∧ u k < ρ) ∧
  t + n ≤ W ∧
  |(W : ℝ) / P - g.size| < δ ∧ |(a : ℝ) / ρ - g.lo| < δ ∧ |((a + n : ℕ) : ℝ) / ρ - g.hi| < δ ∧ |(t : ℝ) / W - g.start| < δ ∧
  |(ρ : ℝ) / W - g.slope| < δ ∧ |(j : ℝ) / P - sp.size| < δ ∧ |(d : ℝ) / P - sp.low| < δ ∧ |(l : ℝ) / P - sp.land| < δ

theorem cut_of {c : FiniteChartCode} {x : PalmSample} {P δ : ℝ} {m : MosaicMarks} {g : EntryFrame} {sp : Spot} {r : EntryMode × Option ℕ}
    (hv : P1291.Visits x.2.1.2) (hsw : ∃ a u v, requestAt c sp.piece = some (.sweep a u v)) (hup : sp.up = false)
    (hs : ∃ v, beforePoint c sp.piece x P m = some v ∧ PointNear δ P x v g) (hh : Hits c x P m r δ sp) :
    ∃ ρ W a n t d j l u, Cut x P δ g sp r ρ W a n t d j l u := by
  obtain ⟨q, d, z, i, e, h1, h2, h3, h4, rfl, h6, h7⟩ := hh
  obtain ⟨a, u, v, ha⟩ := hsw
  obtain ⟨w, w1, -, -, w4, ⟨d0, y1, y2, y3, y4⟩, lo, n, st, x1, x2, x3, x4, x5, x6, x7, x8⟩ := hs
  have : w = (d, pointed z) := by
    simp only [beforePoint, h1, h2, h3, Option.bind_eq_bind, Option.bind_some] at w1
    exact (Option.some.inj w1).symm
  subst this
  cases hst : e.step with
  | face s r => rw [hst] at h7; simp only at h7; rw [hup] at h7; cases h7
  | bridge s j =>
    rw [hst] at h7
    obtain ⟨-, rfl, h8, h9⟩ := h7
    obtain ⟨c1, c2, c3, c4⟩ := sample_cut hv h1 ha h2 h3 x3 x4 x2 h4 hst
    refine ⟨d.originalRim.length, (pointed z).length, lo, n, st, _, j, _, rimSlot x.2.1 d,
      ⟨detachedCaller x.2.1 d e, by rw [c1], c2, c3, c4⟩, fun h0 k => ?_, x2, w4, x5, x6, x7, x8, c1 ▸ h6, h8, h9⟩
    have hC := P964.clear_mosaic _ h2
    obtain ⟨r1, -, r3⟩ := rimSlot_spec (y := x.2.1) hC.nodup h0 k
    refine ⟨?_, r1⟩
    rw [← r3]
    simp only [poolLabel, y1, labelIn, Option.map_some, Option.getD_some, rimPlace, FanCaller.targetAt]
    simp only at y3 y4
    rw [y3, y4]

/-- Labels of the disk against the labels of the limit. -/
theorem label_near {g : EntryFrame} (hg : g.Arc) {α β γ : ℤ} {j ρ r : ℕ} {ε η : ℝ} (hε : 0 < ε) (h0 : 0 < ρ) (hj : 0 < j) (hr : r < ρ)
    (h1 : |(α : ℝ) / ρ - g.lo| < η) (h2 : |(β : ℝ) / ρ - g.hi| < η) (h3 : |((α + γ : ℤ) : ℝ) / j - g.start| < η)
    (h4 : |(ρ : ℝ) / j - g.slope| < η) (h5 : β + γ ≤ j) (hη : η * (g.slope + 3) ≤ ε) (hη' : η ≤ 1)
    (e1 : ε ≤ |(r : ℝ) / ρ - g.lo|) (e2 : ε ≤ |(r : ℝ) / ρ - g.hi|) :
    LabelNear ε (.inr (putAt α β γ j r)) (.inr (g.place ((r : ℝ) / ρ))) := by
  have hρ : (0 : ℝ) < ρ := by exact_mod_cast h0
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hη0 : 0 < η := (abs_nonneg _).trans_lt h1
  have hs := hg.2.2.2.2.1
  have hηε : η ≤ ε := by nlinarith
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  obtain ⟨b1, b2⟩ := abs_lt.1 h2
  simp only [LabelNear]
  by_cases hin : α ≤ r ∧ (r : ℤ) < β
  · have c1 : (α : ℝ) / ρ ≤ (r : ℝ) / ρ := by gcongr; exact_mod_cast hin.1
    have c2 : (r : ℝ) / ρ ≤ (β : ℝ) / ρ := by gcongr; exact_mod_cast hin.2.le
    have d1 : g.lo < (r : ℝ) / ρ := by
      rcases le_abs.1 e1 with h | h <;> linarith
    have d2 : (r : ℝ) / ρ < g.hi := by
      rcases le_abs.1 e2 with h | h <;> linarith
    have hp := place_lt hg ⟨d1, d2⟩
    have hq : putAt α β γ j r < 1 := by
      rw [putAt, ite_eq_left hin, div_lt_one hj']
      exact_mod_cast (by omega : (r + γ : ℤ) < j)
    refine ⟨?_, hq.le, iff_of_false hq.ne hp.ne⟩
    rw [putAt, ite_eq_left hin, EntryFrame.place, ite_eq_left ⟨d1, d2⟩]
    have key : ((r + γ : ℤ) : ℝ) / j - (g.start + g.slope * ((r : ℝ) / ρ - g.lo)) =
        ((r : ℝ) / ρ - (α : ℝ) / ρ) * ((ρ : ℝ) / j - g.slope) - g.slope * ((α : ℝ) / ρ - g.lo) + (((α + γ : ℤ) : ℝ) / j - g.start) := by
      push_cast; field_simp; ring
    rw [key]
    have c3 : (r : ℝ) / ρ ≤ 1 := (div_le_one hρ).2 (by exact_mod_cast hr.le)
    have c4 : |(r : ℝ) / ρ - (α : ℝ) / ρ| ≤ 1 + η := by
      rw [abs_of_nonneg (by linarith)]
      linarith [hg.1]
    have t1 : |((r : ℝ) / ρ - (α : ℝ) / ρ) * ((ρ : ℝ) / j - g.slope)| ≤ (1 + η) * η := by
      rw [abs_mul]; exact mul_le_mul c4 h4.le (abs_nonneg _) (by linarith)
    have t2 : |g.slope * ((α : ℝ) / ρ - g.lo)| ≤ g.slope * η := by
      rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left h1.le hs.le
    have t3 := abs_add_le (((r : ℝ) / ρ - (α : ℝ) / ρ) * ((ρ : ℝ) / j - g.slope) - g.slope * ((α : ℝ) / ρ - g.lo)) (((α + γ : ℤ) : ℝ) / j - g.start)
    have t4 := abs_sub (((r : ℝ) / ρ - (α : ℝ) / ρ) * ((ρ : ℝ) / j - g.slope)) (g.slope * ((α : ℝ) / ρ - g.lo))
    nlinarith
  · have : ¬ (g.lo < (r : ℝ) / ρ ∧ (r : ℝ) / ρ < g.hi) := by
      rintro ⟨d1, d2⟩
      apply hin
      have f1 : (α : ℝ) / ρ < (r : ℝ) / ρ := by
        rcases le_abs.1 e1 with h | h <;> linarith
      have f2 : (r : ℝ) / ρ < (β : ℝ) / ρ := by
        rcases le_abs.1 e2 with h | h <;> linarith
      rw [div_lt_div_iff_of_pos_right hρ] at f1 f2
      exact ⟨by exact_mod_cast f1.le, by exact_mod_cast f2⟩
    rw [putAt, ite_eq_right hin, EntryFrame.place, ite_eq_right this]
    simpa using hε

/-- A fresh entry. -/
theorem fresh_near {ε P : ℝ} {K : ℕ} {w : World} {x : PalmSample} {D : FanCaller (ST1.representative x.2.1.1.1)} {j : ℕ} {g : EntryFrame}
    (hε : 0 < ε) (hD : D.fresh = true) (hp : g.present = true) (hf : g.fresh = true) (hs : g.positive = D.positive)
    (hj : |(j : ℝ) / P - g.size| < ε) : EntryNear ε K P w (callerMode x.2.1 D, some j) g := by
  have e : callerMode x.2.1 D = (true, (D.positive, callerDirection x.2.1 D), freshMode.2.2) := by simp only [callerMode, hD, ite_true]
  rw [e]
  refine ⟨?_, ⟨?_, fun h => ?_⟩, fun k _ _ _ => ?_, ?_, ?_, ?_⟩
  · simp [EntryFrame.mode, hp, hf]
  · simp [EntryFrame.mode, hp, EntryFrame.signs, hs]
  · rw [hp] at h; cases h
  · simp only [EntryFrame.mode, hp, ite_true, EntryFrame.labels, hf]
    simp [freshMode, LabelNear]
  · simpa [SizeNear, scaledSize, EntryFrame.scaled, hp] using hj
  · simpa [fixedExtra, freshMode, P1192.lowLabel, EntryFrame.ends, hf] using hε
  · simpa [fixedExtra, freshMode, labelOr, EntryFrame.ends, hf] using hε

theorem cut_diff (a t W p0 : ℕ) (l : ℤ) (s : F14.Side) : cutHi a t W p0 l s - cutLo a t W p0 l s = l - p0 := by
  cases s <;> simp only [cutHi, cutLo] <;> ring

theorem child_diff {g : EntryFrame} (hg : g.Arc) (h0 : 0 < g.size) (sp : Spot) :
    childHi g sp - childLo g sp = (sp.land - sp.edge g) / (g.slope * g.size) := by
  have := (mul_pos hg.2.2.2.2.1 h0).ne'
  unfold childHi childLo
  cases sp.side <;> simp only [] <;> field_simp <;> ring

/-- **Convergence of a bridge disk along a sequence of samples.** -/
theorem child_seq {g : EntryFrame} {sp : Spot} {key : Option ℕ × ℕ} (hg0 : 0 < g.size) (hA : g.Arc) (hs : 0 < sp.size) (hup : sp.up = false)
    (hne : sp.land ≠ sp.edge g) {x : ℕ → PalmSample} {P δ : ℕ → ℝ} {r : ℕ → EntryMode × Option ℕ} (hδ : Tendsto δ atTop (𝓝 0))
    (hP : Tendsto P atTop atTop) (hc : ∀ n, ∃ ρ W a k t d j l u, Cut (x n) (P n) (δ n) g sp (r n) ρ W a k t d j l u) :
    (sp.edge g < sp.land → (childFrame key g sp).Arc) ∧ ∀ ε : ℝ, 0 < ε → ∀ (K : ℕ) (w : ℕ → World), (∀ n k, (w n).1 g.pool k = poolLabel (x n) g.pool k) →
      ∀ᶠ n in atTop, EntryNear ε K (P n) (w n) (r n) (childFrame key g sp) := by
  choose ρ W a k t d j l u hD hu h1 h2 h3 h4 h5 h6 h7 h8 h9 using hc
  have near : ∀ {f : ℕ → ℝ} {A : ℝ}, (∀ n, |f n - A| < δ n) → Tendsto f atTop (𝓝 A) := fun h =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact (h n).le) hδ)
  have N : Numbers g sp P ρ W a k t d j l := ⟨hP, near h2, near h3, near h4, near h5, near h6, near h7, near h8, near h9, h1⟩
  have hsl := hA.2.2.2.2.1
  obtain ⟨c1, c2, c3, c4, c5⟩ := N.cuts hg0 hsl hA.2.2.2.1 hs
  have hgap : Tendsto (fun i => ((l i - (max (outOf (t i) (k i) (W i) sp.side) (d i) : ℕ) : ℤ) : ℝ) / P i) atTop (𝓝 (sp.land - sp.edge g)) := by
    refine (N.land.sub (N.brink hg0 hsl hA.2.2.2.1)).congr fun i => ?_
    push_cast; ring
  have hPpos := hP.eventually_gt_atTop 0
  have big : ∀ {f : ℕ → ℝ} {A : ℝ}, 0 < A → Tendsto (fun i => f i / P i) atTop (𝓝 A) → ∀ C, ∀ᶠ i in atTop, C < f i := fun hA h C => by
    filter_upwards [(h.pos_mul_atTop hA hP).eventually_gt_atTop C, hPpos] with i hi hp
    rwa [div_mul_cancel₀ _ hp.ne'] at hi
  have size : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, |(j i : ℝ) / P i - sp.size| < ε := fun ε hε => by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 N.size ε hε
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨fun h => absurd h hlt.not_gt, fun ε hε K w hw => ?_⟩
    have e : childFrame key g sp = ⟨true, true, false, key, sp.size, [], 0, 1, 0, 1⟩ := by
      unfold childFrame; rw [ite_eq_right (by simp [hup]), ite_eq_left hlt.le]
    have hneg := big (sub_pos.2 hlt) ((hgap.neg.congr fun i => (neg_div _ _).symm).trans (by rw [neg_sub])) 0
    filter_upwards [hneg, size ε hε] with i i1 i2
    obtain ⟨D, d1, d2, d3, -⟩ := hD i
    rw [d1, e]
    refine fresh_near hε (d3.2 ?_) rfl rfl d2.symm i2
    have : l i - (max (outOf (t i) (k i) (W i) sp.side) (d i) : ℕ) < 0 := by
      have := neg_pos.1 i1
      exact_mod_cast this
    have := cut_diff (a i) (t i) (W i) (max (outOf (t i) (k i) (W i) sp.side) (d i)) (l i) sp.side
    omega
  have e : childFrame key g sp = ⟨true, false, false, key, sp.size, g.pool, childLo g sp, childHi g sp, childStart g sp, g.slope * g.size / sp.size⟩ := by
    unfold childFrame; rw [ite_eq_right (by simp [hup]), ite_eq_right (not_le.2 hgt)]
  have hwide : ∀ᶠ i in atTop, cutLo (a i) (t i) (W i) (max (outOf (t i) (k i) (W i) sp.side) (d i)) (l i) sp.side + 2 ≤
      cutHi (a i) (t i) (W i) (max (outOf (t i) (k i) (W i) sp.side) (d i)) (l i) sp.side := by
    filter_upwards [big (sub_pos.2 hgt) hgap 2] with i hi
    have : 2 < l i - (max (outOf (t i) (k i) (W i) sp.side) (d i) : ℕ) := by exact_mod_cast hi
    have := cut_diff (a i) (t i) (W i) (max (outOf (t i) (k i) (W i) sp.side) (d i)) (l i) sp.side
    omega
  have hρ : ∀ᶠ i in atTop, 0 < ρ i := by
    filter_upwards [big (mul_pos hsl hg0) (N.whole hg0) 0] with i hi
    exact_mod_cast hi
  have hj : ∀ᶠ i in atTop, 0 < j i := by
    filter_upwards [big hs N.size 0] with i hi
    exact_mod_cast hi
  have hslope : 0 < g.slope * g.size / sp.size := div_pos (mul_pos hsl hg0) hs
  have hstop : (childFrame key g sp).stop = childStart g sp + (sp.land - sp.edge g) / sp.size := by
    rw [e]
    simp only [EntryFrame.stop]
    rw [child_diff hA hg0]
    have := (mul_pos hsl hg0).ne'
    field_simp
  have hArc : (childFrame key g sp).Arc := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e]
      refine ge_of_tendsto c1 ?_
      filter_upwards [hwide] with i hi
      obtain ⟨_, _, _, _, d4⟩ := hD i
      exact div_nonneg (by exact_mod_cast (d4 (by omega)).1) (Nat.cast_nonneg _)
    · rw [e]
      have := child_diff hA hg0 sp
      have h : 0 < (sp.land - sp.edge g) / (g.slope * g.size) := div_pos (sub_pos.2 hgt) (mul_pos hsl hg0)
      change childLo g sp < childHi g sp
      linarith
    · rw [e]
      refine le_of_tendsto c2 ?_
      filter_upwards [hwide, hρ] with i hi hr
      obtain ⟨_, _, _, _, d4⟩ := hD i
      rw [div_le_one (by exact_mod_cast hr)]
      exact_mod_cast (d4 (by omega)).2.1
    · rw [e]
      refine ge_of_tendsto c3 ?_
      filter_upwards [hwide] with i hi
      obtain ⟨_, _, _, _, d4⟩ := hD i
      exact div_nonneg (by exact_mod_cast (d4 (by omega)).2.2.1) (Nat.cast_nonneg _)
    · rw [e]; exact hslope
    · rw [hstop]
      refine le_of_tendsto c4 ?_
      filter_upwards [hwide, hj] with i hi hr
      obtain ⟨_, _, _, _, d4⟩ := hD i
      rw [div_le_one (by exact_mod_cast hr)]
      exact_mod_cast (d4 (by omega)).2.2.2.1
  refine ⟨fun _ => hArc, fun ε hε K w hw => ?_⟩
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * (g.slope * g.size / sp.size + 3) ≤ ε := by
    have h3 : 0 < g.slope * g.size / sp.size + 3 := by linarith
    exact ⟨min 1 (ε / (g.slope * g.size / sp.size + 3)), lt_min one_pos (div_pos hε h3), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) h3.le).trans (div_mul_cancel₀ _ h3.ne').le⟩
  have dist : ∀ {f : ℕ → ℝ} {A : ℝ}, Tendsto f atTop (𝓝 A) → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, |f i - A| < η := fun h η hη => by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 h η hη
  have hj1 : ∀ᶠ i in atTop, 1 / (j i : ℝ) < ε / 2 := by
    filter_upwards [big hs N.size (2 / ε)] with i hi
    have h0 : (0 : ℝ) < j i := (by positivity : (0 : ℝ) < 2 / ε).trans hi
    rw [div_lt_iff₀ hε] at hi
    rw [div_lt_iff₀ h0]; linarith
  filter_upwards [hwide, hρ, hj, dist c1 η hη, dist c2 η hη, dist c3 η hη, dist c5 η hη, dist c3 _ (half_pos hε), dist c4 _ (half_pos hε),
    hj1, size ε hε] with i i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11
  obtain ⟨D, d1, d2, d3, d4⟩ := hD i
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := d4 (by omega)
  have hf : D.fresh = false := by
    cases h : D.fresh with
    | false => rfl
    | true => have := d3.1 h; omega
  have em : (callerMode (x i).2.1 D).1 = false ∧ (callerMode (x i).2.1 D).2.1.1 = false := by
    simp [callerMode, hf, callerNode, d2]
  obtain ⟨n1, n2⟩ := ends_read f5 f6 f1 i1 f2 f3 f4
  rw [d1]
  have hends : (childFrame key g sp).ends = (childStart g sp, childStart g sp + (sp.land - sp.edge g) / sp.size) := by
    rw [← hstop, EntryFrame.ends, ite_eq_left (by rw [e]; exact ⟨rfl, rfl⟩), e]
  refine ⟨?_, ⟨?_, fun h => ?_⟩, fun q _ q1 q2 => ?_, ?_, ?_, ?_⟩
  · rw [em.1, e]; rfl
  · rw [em.2, e]; rfl
  · rw [e] at h; cases h
  · have hp : (childFrame key g sp).pool = g.pool := by rw [e]
    obtain ⟨u1, u2⟩ := hu i i2 q
    have e2 : ((childFrame key g sp).mode (w i)).2.2.1 q = .inr ((childFrame key g sp).place ((u i q : ℝ) / ρ i)) := by
      rw [mode_labels, EntryFrame.labels, ite_eq_left (by rw [e]; exact ⟨rfl, rfl⟩), hp, hw, u1]
    rw [e2, f5]
    rw [hp, hw, u1] at q1 q2
    exact label_near hArc hε i2 i3 u2 (by rw [e]; exact i4) (by rw [e]; exact i5) (by rw [e]; exact i6) (by rw [e]; exact i7) f4
      (by rw [e]; exact hη2) hη1 q1 q2
  · rw [e]; exact i11
  · rw [hends]
    have := abs_sub_le (fixedExtra (callerMode (x i).2.1 D)).2.1 _ (childStart g sp) |>.trans (add_le_add n1 i8.le)
    linarith
  · rw [hends]
    have := abs_sub_le (fixedExtra (callerMode (x i).2.1 D)).2.2 _ (childStart g sp + (sp.land - sp.edge g) / sp.size) |>.trans (add_le_add n2 i9.le)
    linarith

end CriticalFK.P2124
