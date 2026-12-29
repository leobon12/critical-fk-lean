import CriticalFK.P101Window

/-! P114: a label which is strictly transmitted between a state and a later jump, and which lies
below the left limit at the jump, has a uniform positive buffer before the jump (p. 45). So
the prefix clause L4.8a applies up to every time before the jump. Paths only. -/
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P114
open CriticalFK.S05

theorem continuous_sideValue (i : Bool) : Continuous fun x : Split => sideValue x i := by
  cases i
  · exact continuous_fst
  · exact continuous_snd

/-- Near a time, off this time, both faces stay above any level below both faces. -/
theorem near_low (z : LengthPath) (i : Bool) {w : ℝ≥0} {l : ℝ}
    (hr : l < sideValue (z.val w) i) (hl : 0 < w → l < sideValue (pre z w) i) :
    ∀ᶠ x in 𝓝 w, x ≠ w → l ≤ apertureLow z i x := by
  have hc := continuous_sideValue i
  have R : ∀ᶠ x in 𝓝[>] w, l < sideValue (z.val x) i :=
    ((hc.tendsto _).comp (z.2.isRightContinuous w)).eventually (lt_mem_nhds hr)
  have L : ∀ᶠ x in 𝓝[<] w, l < sideValue (z.val x) i := by
    rcases eq_or_ne w 0 with h | h
    · have : 𝓝[<] w = ⊥ := by rw [h]; exact nhdsLT_eq_bot_iff.2 (Or.inl isBot_bot)
      rw [this]; exact eventually_bot
    · exact ((hc.tendsto _).comp (P101.tendsto_pre z w)).eventually
        (lt_mem_nhds (hl (pos_iff_ne_zero.2 h)))
  have E : ∀ᶠ y in 𝓝 w, y ≠ w → l < sideValue (z.val y) i := by
    rw [eventually_nhdsWithin_iff] at R L
    filter_upwards [R, L] with y h1 h2 hy
    exact (lt_or_gt_of_ne hy).elim h2 h1
  filter_upwards [eventually_eventually_nhds.2 E] with x hx hxw
  refine le_min ?_ (hx.self_of_nhds hxw).le
  rcases eq_or_ne x 0 with h | h
  · have h0 : pre z x = z.val x := by
      unfold pre
      refine leftLim_eq_of_eq_bot _ ?_
      rw [h]; exact nhdsLT_eq_bot_iff.2 (Or.inl isBot_bot)
    rw [h0]; exact (hx.self_of_nhds hxw).le
  · have := P101.lt_neBot (pos_iff_ne_zero.2 h)
    refine ge_of_tendsto ((hc.tendsto _).comp (P101.tendsto_pre z x)) ?_
    have h1 : ∀ᶠ y in 𝓝[<] x, y ≠ w := (eventually_ne_nhds hxw).filter_mono nhdsWithin_le_nhds
    filter_upwards [hx.filter_mono nhdsWithin_le_nhds, h1] with y hy h2
    exact (hy h2).le

theorem buffer (z : LengthPath) (i : Bool) {s v : ℝ≥0} {h : ℝ} (hsv : s < v)
    (h0 : h < sideValue (z.val s) i) (hpre : h < sideValue (pre z v) i)
    (hst : StrictBetween z i s v h) :
    ∃ η : ℝ, 0 < η ∧ ∀ u ∈ Ico s v, Protected z i s u h η := by
  have key : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Icc s v, x ∈ Ioo s v → h + η ≤ apertureLow z i x := by
    refine isCompact_Icc.induction_on (p := fun A => ∃ η : ℝ, 0 < η ∧
      ∀ x ∈ A, x ∈ Ioo s v → h + η ≤ apertureLow z i x) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro A B hAB ⟨η, hη, hB⟩
      exact ⟨η, hη, fun x hx => hB x (hAB hx)⟩
    · rintro A B ⟨η, hη, hA⟩ ⟨η', hη', hB⟩
      refine ⟨min η η', lt_min hη hη', fun x hx hsx => ?_⟩
      rcases hx with hx | hx
      · linarith [hA x hx hsx, min_le_left η η']
      · linarith [hB x hx hsx, min_le_right η η']
    · intro w hw
      -- at `s` only the right face is needed, at `v` only the left one
      rcases hw.1.eq_or_lt with rfl | hsw
      · have hc := continuous_sideValue i
        have R : ∀ᶠ x in 𝓝[>] s, (h + sideValue (z.val s) i) / 2 < sideValue (z.val x) i :=
          ((hc.tendsto _).comp (z.2.isRightContinuous s)).eventually (lt_mem_nhds (by linarith))
        obtain ⟨r, hr, hR⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hsv).1 R
        refine ⟨Iio r, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr),
          (sideValue (z.val s) i - h) / 2, by linarith, fun x hx hsx => ?_⟩
        have hx1 : x ∈ Ioo s r := ⟨hsx.1, hx⟩
        have e : h + (sideValue (z.val s) i - h) / 2 = (h + sideValue (z.val s) i) / 2 := by ring
        rw [e]
        have := P101.lt_neBot ((zero_le).trans_lt hsx.1)
        refine le_min (ge_of_tendsto ((hc.tendsto _).comp (P101.tendsto_pre z x)) ?_) (le_of_lt (hR hx1))
        filter_upwards [Ioo_mem_nhdsLT hsx.1] with y hy
        exact le_of_lt (hR ⟨hy.1, hy.2.trans hx1.2⟩)
      rcases hw.2.eq_or_lt with rfl | hwv
      · have hc := continuous_sideValue i
        have L : ∀ᶠ x in 𝓝[<] w, (h + sideValue (pre z w) i) / 2 < sideValue (z.val x) i :=
          ((hc.tendsto _).comp (P101.tendsto_pre z w)).eventually (lt_mem_nhds (by linarith))
        obtain ⟨r, hr, hL⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hsv).1 L
        refine ⟨Ioi r, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr),
          (sideValue (pre z w) i - h) / 2, by linarith, fun x hx hsx => ?_⟩
        have e : h + (sideValue (pre z w) i - h) / 2 = (h + sideValue (pre z w) i) / 2 := by ring
        rw [e]
        have := P101.lt_neBot ((zero_le).trans_lt hsx.1)
        refine le_min (ge_of_tendsto ((hc.tendsto _).comp (P101.tendsto_pre z x)) ?_)
          (le_of_lt (hL ⟨hx, hsx.2⟩))
        filter_upwards [Ioo_mem_nhdsLT (show r < x from hx)] with y hy
        exact le_of_lt (hL ⟨hy.1, hy.2.trans hsx.2⟩)
      · have hlow := hst.2 w ⟨hsw, hwv⟩
        have h1 : apertureLow z i w ≤ sideValue (pre z w) i := min_le_left _ _
        have h2 : apertureLow z i w ≤ sideValue (z.val w) i := min_le_right _ _
        refine ⟨{x | x ≠ w → (h + apertureLow z i w) / 2 ≤ apertureLow z i x},
          mem_nhdsWithin_of_mem_nhds (near_low z i (by linarith) fun _ => by linarith),
          (apertureLow z i w - h) / 2, by linarith, fun x hx _ => ?_⟩
        by_cases hxw : x = w
        · rw [hxw]; linarith
        · have := hx hxw; linarith
  obtain ⟨η, hη, H⟩ := key
  refine ⟨min η (sideValue (z.val s) i - h), lt_min hη (by linarith), fun u hu => ⟨hu.1,
    lt_min hη (by linarith), by linarith [min_le_right η (sideValue (z.val s) i - h)], fun x hx => ?_⟩⟩
  have hx1 : x ∈ Ioo s v := ⟨hx.1, hx.2.trans_lt hu.2⟩
  linarith [H x (Ioo_subset_Icc_self hx1) hx1, min_le_left η (sideValue (z.val s) i - h)]

/-- For a negative aperture the hypotheses are those of the last clause of L4.8b. -/
theorem buffer_negative (z : LengthPath) (i : Bool) {s v : ℝ≥0} {h : ℝ}
    (h0 : h < sideValue (z.val s) i) (hneg : sideValue (z.val v) i ≤ sideValue (pre z v) i)
    (hap : h ∈ aperture z i v) (hst : StrictBetween z i s v h) :
    ∃ η : ℝ, 0 < η ∧ ∀ u ∈ Ico s v, Protected z i s u h η :=
  buffer z i hst.1 h0 (by have := hap.2; rwa [apertureHigh, max_eq_left hneg] at this) hst

end CriticalFK.P114
