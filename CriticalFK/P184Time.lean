import CriticalFK.S07DefsConvergence
import CriticalFK.P101Window
import CriticalFK.P164Ladder
import CriticalFK.P183Contour

/-! P184, part 3. Common time changes: left limits, alignment of macroscopic jumps,
continuity times. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P184
open CriticalFK.S07

theorem value_eq (z : ℝ × ℝ) (a : Side) : S05.sideValue z (toBool a) = coordinate a z := by
  cases a <;> rfl

theorem pre_eq (X : CornerPath) (a : Side) (t : ℝ≥0) :
    S05.sideValue (S05.pre X.2 t) (toBool a) = sideLeft X a t := by
  rw [value_eq]
  by_cases hb : (𝓝[<] t) = ⊥
  · rw [S05.pre, leftLim_eq_of_eq_bot _ hb, sideLeft, leftLim_eq_of_eq_bot _ hb]; rfl
  · have : (𝓝[<] t).NeBot := ⟨hb⟩
    have hc : Continuous (coordinate a) := by
      cases a
      · exact continuous_fst
      · exact continuous_snd
    exact tendsto_nhds_unique ((hc.tendsto _).comp (X.2.2.tendsto_nhdsLT_leftLim t))
      (P183.tendsto_sideLeft X a t)

theorem jump_eq (X : CornerPath) (a : Side) (t : ℝ≥0) :
    S05.sideValue (S05.jump X.2 t) (toBool a) = sideJump X a t := by
  have h1 := pre_eq X a t
  have h2 : S05.sideValue (S05.jump X.2 t) (toBool a) =
      S05.sideValue (X.2.val t) (toBool a) - S05.sideValue (S05.pre X.2 t) (toBool a) := by
    cases a <;> rfl
  rw [h2, h1, value_eq]; rfl

theorem side_dist (X Y : CornerPath) (a : Side) (s t : ℝ≥0) :
    |sidePath X a s - sidePath Y a t| ≤ dist (X.2.val s) (Y.2.val t) := by
  rw [← Real.dist_eq]
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Near a time the other jumps are small. -/
theorem small_jumps (X : CornerPath) (a : Side) (s : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 s, u ≠ s → 0 < u → |sideJump X a u| < δ := by
  have hF : (Prod.fst '' S05.jumpWindow X.2 (s + 1) (δ / 2) \ {s}).Finite :=
    ((P101.window_finite X.2 (s + 1) (half_pos hδ)).image _).sdiff
  filter_upwards [hF.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl),
    Iio_mem_nhds (lt_add_one s)] with u h1 h2 hne h0
  by_contra h
  refine h1 ⟨⟨(u, toBool a), ⟨⟨h0, (mem_Iio.1 h2).le⟩, ?_⟩, rfl⟩, hne⟩
  show δ / 2 < |S05.sideValue (S05.jump X.2 u) (toBool a)|
  rw [jump_eq]; linarith [not_lt.1 h]

/-- Continuity times are dense. -/
theorem exists_continuity (z : RawPath) {s c : ℝ≥0} (h : s < c) :
    ∃ H, s < H ∧ H < c ∧ ContinuousAt z.val H := by
  have hcount : (⋃ k : ℕ, Prod.fst '' S05.jumpWindow z c (1 / ((k : ℝ) + 1))).Countable :=
    countable_iUnion fun k => ((P101.window_finite z c Nat.one_div_pos_of_nat).image _).countable
  obtain ⟨H, hH, hno⟩ : ∃ H ∈ Ioo s c, H ∉ ⋃ k : ℕ, Prod.fst '' S05.jumpWindow z c (1 / ((k : ℝ) + 1)) := by
    by_contra hall
    push Not at hall
    have h1 : (Ioo s c).Countable := hcount.mono hall
    have h2 : (Ioo (s : ℝ) c).Countable := by
      refine (h1.image ((↑) : ℝ≥0 → ℝ)).mono fun x hx => ?_
      exact ⟨⟨x, s.coe_nonneg.trans hx.1.le⟩, ⟨NNReal.coe_lt_coe.1 hx.1, NNReal.coe_lt_coe.1 hx.2⟩, rfl⟩
    exact (Cardinal.Real.Ioo_countable_iff.1 h2).not_gt (NNReal.coe_lt_coe.2 h)
  refine ⟨H, hH.1, hH.2, ?_⟩
  have hz : ∀ i, S05.sideValue (S05.jump z H) i = 0 := by
    intro i
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
    exact hno (mem_iUnion.2 ⟨k, (H, i), ⟨⟨(zero_le).trans_lt hH.1, hH.2.le⟩, hk⟩, rfl⟩)
  have hj : S05.jump z H = 0 := Prod.ext (hz false) (hz true)
  have hl : Function.leftLim z.val H = z.val H := (sub_eq_zero.1 hj).symm
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, z.2.isRightContinuous H⟩
  have := z.2.tendsto_nhdsLT_leftLim H
  rwa [hl] at this

variable {X : CornerPath} {Y : ℕ → CornerPath} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {H : ℝ≥0}

/-- Uniform closeness after a time change passes to left limits. -/
theorem left_close (Y : CornerPath) (l : ℝ≥0 ≃o ℝ≥0) (a : Side) {ε : ℝ}
    (h : ∀ t ≤ H, |sidePath Y a (l t) - sidePath X a t| < ε) {t : ℝ≥0} (h0 : 0 < t) (ht : t ≤ H) :
    |sideLeft Y a (l t) - sideLeft X a t| ≤ ε := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have h1 : Tendsto l (𝓝[<] t) (𝓝[<] (l t)) :=
    tendsto_nhdsWithin_iff.2 ⟨(l.continuous.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => l.lt_iff_lt.2 hs⟩
  refine le_of_tendsto (((P183.tendsto_sideLeft Y a (l t)).comp h1).sub
    (P183.tendsto_sideLeft X a t)).abs ?_
  exact eventually_nhdsWithin_of_forall fun s hs => (h s ((mem_Iio.1 hs).le.trans ht)).le

/-- The convergence clause of `LocalBranchConverges` for one horizon. -/
def TimeClose (X : CornerPath) (Y : ℕ → CornerPath) (l : ℕ → ℝ≥0 ≃o ℝ≥0) (H : ℝ≥0) : Prop :=
  (∀ n, l n H = H) ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ H,
    |((l n t : ℝ≥0) : ℝ) - t| < ε ∧ ∀ a, |sidePath (Y n) a (l n t) - sidePath X a t| < ε

theorem symm_tendsto (hc : TimeClose X Y l H) {s : ℝ≥0} (hs : s < H) {τ : ℕ → ℝ≥0}
    (hτ : Tendsto τ atTop (𝓝 s)) : Tendsto (fun n => (l n).symm (τ n)) atTop (𝓝 s) := by
  have hle : ∀ᶠ n in atTop, (l n).symm (τ n) ≤ H := by
    filter_upwards [hτ.eventually (Iio_mem_nhds hs)] with n hn
    rw [OrderIso.symm_apply_le, hc.1 n]; exact (mem_Iio.1 hn).le
  rw [← NNReal.tendsto_coe] at hτ ⊢
  refine hτ.congr_dist (Metric.tendsto_atTop.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hc.2 ε hε).and hle)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := ((hN n hn).1 _ (hN n hn).2).1
  rw [OrderIso.apply_symm_apply] at h1
  rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, Real.dist_eq]

/-- Macroscopic jumps which converge in time are aligned exactly. -/
theorem align (hc : TimeClose X Y l H) {s : ℝ≥0} (hs : s < H) {τ : ℕ → ℝ≥0}
    (hτ : Tendsto τ atTop (𝓝 s)) (a : Side) {δ : ℝ} (hδ : 0 < δ)
    (hj : ∀ᶠ n in atTop, δ ≤ |sideJump (Y n) a (τ n)|) : ∀ᶠ n in atTop, (l n).symm (τ n) = s := by
  have hr := symm_tendsto hc hs hτ
  filter_upwards [hj, hr.eventually (small_jumps X a s (half_pos hδ)), hr.eventually (Iio_mem_nhds hs),
    hc.2 (δ / 4) (by positivity)] with n h1 h2 h3 h4
  by_contra hne
  set u := (l n).symm (τ n) with hu
  have hlu : l n u = τ n := (l n).apply_symm_apply _
  have h0 : 0 < u := by
    rcases eq_or_ne u 0 with h | h
    · have h5 : τ n = 0 := by rw [← hlu, h]; exact (l n).map_bot
      have h6 : sideJump (Y n) a 0 = 0 := by
        have hb : (𝓝[<] (0 : ℝ≥0)) = ⊥ := nhdsLT_eq_bot_iff.2 (Or.inl isBot_bot)
        rw [sideJump, sideLeft, leftLim_eq_of_eq_bot _ hb, sub_self]
      rw [h5, h6, abs_zero] at h1; linarith
    · exact pos_iff_ne_zero.2 h
  have h5 := (h4 u (mem_Iio.1 h3).le).2 a
  have h6 := left_close (Y n) (l n) a (fun t ht => (h4 t ht).2 a) h0 (mem_Iio.1 h3).le
  have h7 := h2 hne h0
  rw [hlu] at h5 h6
  rw [sideJump] at h1 h7
  obtain ⟨p1, p2⟩ := abs_lt.1 h5
  obtain ⟨p3, p4⟩ := abs_le.1 h6
  obtain ⟨p5, p6⟩ := abs_lt.1 h7
  rcases le_abs.1 h1 with h | h <;> linarith

end CriticalFK.P184
