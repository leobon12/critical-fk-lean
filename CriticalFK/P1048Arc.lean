import CriticalFK.P994

/-! P1048, part 3: matching two parametrized arcs of a simple loop. A real coordinate of the
loop near a point reduces the matching to continuous injective functions of an interval. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc
open scoped Classical

namespace CriticalFK.P1048
open P721 S49 ST3

/-- A continuous injective function carries an interval onto an interval, endpoints to endpoints. -/
theorem interval_image {f : ℝ → ℝ} {c d : ℝ} (h : c < d) (hc : ContinuousOn f (Icc c d))
    (hi : InjOn f (Icc c d)) : ∃ α β, α < β ∧ f '' Icc c d = Icc α β ∧ f '' Ioo c d = Ioo α β ∧
      (f c = α ∧ f d = β ∨ f c = β ∧ f d = α) := by
  have hl : c ∈ Icc c d := left_mem_Icc.2 h.le
  have hr : d ∈ Icc c d := right_mem_Icc.2 h.le
  rcases hc.strictMonoOn_of_injOn_Icc' h.le hi with hm | hm
  · refine ⟨f c, f d, hm hl hr h, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm.monotoneOn hl hx hx.1, hm.monotoneOn hx hr hx.2⟩
      · exact intermediate_value_Icc h.le hc
    · apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm hl (Ioo_subset_Icc_self hx) hx.1, hm (Ioo_subset_Icc_self hx) hr hx.2⟩
      · exact intermediate_value_Ioo h.le hc
  · refine ⟨f d, f c, hm hl hr h, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
    · apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm.antitoneOn hx hr hx.2, hm.antitoneOn hl hx hx.1⟩
      · exact intermediate_value_Icc' h.le hc
    · apply Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨hm (Ioo_subset_Icc_self hx) hr hx.2, hm hl (Ioo_subset_Icc_self hx) hx.1⟩
      · exact intermediate_value_Ioo' h.le hc

/-- An interval inside the image is the image of an interval. -/
theorem interval_preimage {f : ℝ → ℝ} {c d α β : ℝ} (hc : ContinuousOn f (Icc c d))
    (hi : InjOn f (Icc c d)) (h : α < β) (hs : Icc α β ⊆ f '' Icc c d) :
    ∃ c' d', c' < d' ∧ Icc c' d' ⊆ Icc c d ∧ f '' Icc c' d' = Icc α β ∧
      f '' Ioo c' d' = Ioo α β ∧ (f c' = α ∧ f d' = β ∨ f c' = β ∧ f d' = α) := by
  obtain ⟨x, hx, rfl⟩ := hs (left_mem_Icc.2 h.le)
  obtain ⟨y, hy, rfl⟩ := hs (right_mem_Icc.2 h.le)
  have key : ∀ {x y}, x ∈ Icc c d → y ∈ Icc c d → x < y →
      Icc x y ⊆ Icc c d ∧ ∃ α β, α < β ∧ f '' Icc x y = Icc α β ∧ f '' Ioo x y = Ioo α β ∧
        (f x = α ∧ f y = β ∨ f x = β ∧ f y = α) := fun {x y} hx hy hxy =>
    have hs : Icc x y ⊆ Icc c d := Icc_subset_Icc hx.1 hy.2
    ⟨hs, interval_image hxy (hc.mono hs) (hi.mono hs)⟩
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨hs, α, β, hab, h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := key hx hy hxy
    · exact ⟨x, y, hxy, hs, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    · exact (lt_asymm h hab).elim
  · exact (lt_irrefl _ h).elim
  · obtain ⟨hs, α, β, hab, h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := key hy hx hxy
    · exact (lt_asymm h hab).elim
    · exact ⟨y, x, hxy, hs, h1, h2, Or.inr ⟨rfl, rfl⟩⟩

/-- A real coordinate on a relative neighbourhood `N` of a point of the loop. -/
theorem exists_coordinate {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) {p : ℂ} (hp : p ∈ flat L.trace) :
    ∃ (θ : ℂ → ℝ) (N : Set ℂ), N ⊆ flat L.trace ∧ N ∈ 𝓝[flat L.trace] p ∧ p ∈ N ∧
      ContinuousOn θ N ∧ InjOn θ N := by
  obtain ⟨c⟩ := P994.coordinatesExist_of L hs hsub h0 (inside L) (Or.inl rfl) p hp
  let N := flat L.trace ∩ {z | c.f z ≠ 1}
  have ck : ContinuousOn c.f (flat L.trace) := c.cont.mono subset_union_right
  have hpN : c.f p ≠ 1 := by rw [c.root]; norm_num
  refine ⟨fun z => (S04.uncayley (c.f z)).re, N, inter_subset_left, ?_, ⟨hp, hpN⟩, ?_, ?_⟩
  · exact inter_mem self_mem_nhdsWithin ((ck p hp).eventually_ne hpN)
  · intro z hz
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt
      ((P223.unc_cont hz.2).comp_continuousWithinAt ((ck z hz.1).mono inter_subset_left))
  · intro z hz w hw he
    have e1 := P223.unc_real hz.2 (c.edge z hz.1)
    have e2 := P223.unc_real hw.2 (c.edge w hw.1)
    have e3 : S04.uncayley (c.f z) = S04.uncayley (c.f w) := by
      rw [← e1, ← e2]; exact congrArg _ he
    have e4 := congrArg S04.cayley e3
    rw [P88.cayley_uncayley hz.2, P88.cayley_uncayley hw.2] at e4
    exact c.inj (Or.inr hz.1) (Or.inr hw.1) e4

/-- Two arcs through the same point of a simple loop have matching subintervals, as short as we like,
and the common arc is a relative neighbourhood of the point. -/
theorem match_arcs {L : Loop} (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L) {a b : ℝ → ℂ} {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (ca : ContinuousOn a I) (cb : ContinuousOn b J) (ia : InjOn a I) (ib : InjOn b J)
    (ma : MapsTo a I (flat L.trace)) (mb : MapsTo b J (flat L.trace))
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ J) (he : a x = b y) {ε : ℝ} (hε : 0 < ε) :
    ∃ r c d, 0 < r ∧ r < ε ∧ c < d ∧ y - ε < c ∧ d < y + ε ∧ Icc (x - r) (x + r) ⊆ I ∧ Icc c d ⊆ J ∧
      a '' Icc (x - r) (x + r) = b '' Icc c d ∧ a '' Ioo (x - r) (x + r) = b '' Ioo c d ∧
      (a (x - r) = b c ∧ a (x + r) = b d ∨ a (x - r) = b d ∧ a (x + r) = b c) ∧
      a '' Ioo (x - r) (x + r) ∈ 𝓝[flat L.trace] (a x) := by
  obtain ⟨θ, N, hNK, hN, hpN, cθ, iθ⟩ := exists_coordinate hs hsub h0 (ma hx)
  have small : ∀ {f : ℝ → ℂ} {T : Set ℝ} {t : ℝ}, IsOpen T → t ∈ T → ContinuousOn f T →
      MapsTo f T (flat L.trace) → f t = a x → ∃ s > 0, s < ε ∧ Icc (t - s) (t + s) ⊆ T ∧
        MapsTo f (Icc (t - s) (t + s)) N := by
    intro f T t hT ht hf hm hft
    have h1 : f ⁻¹' N ∈ 𝓝 t := by
      have h2 : Tendsto f (𝓝[T] t) (𝓝[flat L.trace] (a x)) := hft ▸
        tendsto_nhdsWithin_iff.2 ⟨hf t ht, eventually_mem_nhdsWithin.mono fun z hz => hm hz⟩
      have := h2 hN
      rwa [hT.nhdsWithin_eq ht] at this
    obtain ⟨s, hs, hsb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem h1 (hT.mem_nhds ht))
    refine ⟨min s (ε / 2), lt_min hs (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
    have h3 : Icc (t - min s (ε / 2)) (t + min s (ε / 2)) ⊆ Metric.closedBall t s := by
      rw [← Real.closedBall_eq_Icc]; exact Metric.closedBall_subset_closedBall (min_le_left _ _)
    exact ⟨fun z hz => (hsb (h3 hz)).2, fun z hz => (hsb (h3 hz)).1⟩
  obtain ⟨s, hs0, hsε, hsJ, hsN⟩ := small hJ hy cb mb he.symm
  obtain ⟨r₀, hr0, hrε, hrI, hrN⟩ := small hI hx ca ma rfl
  have cB : ContinuousOn (θ ∘ b) (Icc (y - s) (y + s)) := cθ.comp (cb.mono hsJ) hsN
  have iB : InjOn (θ ∘ b) (Icc (y - s) (y + s)) := iθ.comp (ib.mono hsJ) hsN
  have cA : ContinuousOn (θ ∘ a) (Icc (x - r₀) (x + r₀)) := cθ.comp (ca.mono hrI) hrN
  have iA : InjOn (θ ∘ a) (Icc (x - r₀) (x + r₀)) := iθ.comp (ia.mono hrI) hrN
  obtain ⟨α, β, -, -, hB, -⟩ := interval_image (by linarith) cB iB
  have hxm : (θ ∘ a) x ∈ Ioo α β := by
    rw [← hB, Function.comp_apply, he]; exact ⟨y, ⟨by linarith, by linarith⟩, rfl⟩
  have hnx : Icc (x - r₀) (x + r₀) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨r₁, hr1, hrb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hnx ((cA.continuousAt hnx).preimage_mem_nhds (isOpen_Ioo.mem_nhds hxm)))
  let r := min r₁ r₀
  have hr : 0 < r := lt_min hr1 hr0
  have hr₀ : r ≤ r₀ := min_le_right _ _
  have hsr : Icc (x - r) (x + r) ⊆ Icc (x - r₀) (x + r₀) := Icc_subset_Icc (by linarith) (by linarith)
  have hsr1 : Icc (x - r) (x + r) ⊆ Metric.closedBall x r₁ := by
    rw [← Real.closedBall_eq_Icc]; exact Metric.closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨α', β', hab, hA1, hA2, hA3⟩ :=
    interval_image (show x - r < x + r by linarith) (cA.mono hsr) (iA.mono hsr)
  have hin : Icc α' β' ⊆ (θ ∘ b) '' Ioo (y - s) (y + s) := by
    rw [← hA1, hB]; rintro _ ⟨z, hz, rfl⟩; exact (hrb (hsr1 hz)).2
  obtain ⟨c, d, hcd, hsc, hB1, hB2, hB3⟩ := interval_preimage cB iB hab
    (hin.trans (image_mono Ioo_subset_Icc_self))
  have hm {z w : ℝ} (hz : z ∈ Icc (x - r) (x + r)) (hw : w ∈ Icc c d)
      (h : (θ ∘ a) z = (θ ∘ b) w) : a z = b w := iθ (hrN (hsr hz)) (hsN (hsc hw)) h
  have hl : c ∈ Icc c d := left_mem_Icc.2 hcd.le
  have hd : d ∈ Icc c d := right_mem_Icc.2 hcd.le
  have hl' : x - r ∈ Icc (x - r) (x + r) := left_mem_Icc.2 (by linarith)
  have hd' : x + r ∈ Icc (x - r) (x + r) := right_mem_Icc.2 (by linarith)
  have im (S T : Set ℝ) (hS : S ⊆ Icc (x - r) (x + r)) (hT : T ⊆ Icc c d)
      (h : (θ ∘ a) '' S = (θ ∘ b) '' T) : a '' S = b '' T := by
    rw [image_comp, image_comp] at h
    exact (iθ.image_eq_image_iff ((mapsTo_iff_image_subset.1 (hrN.mono_left (hS.trans hsr))))
      ((mapsTo_iff_image_subset.1 (hsN.mono_left (hT.trans hsc))))).1 h
  refine ⟨r, c, d, hr, hr₀.trans_lt hrε, hcd, ?_, ?_, hsr.trans hrI, hsc.trans hsJ,
    im _ _ subset_rfl subset_rfl (hA1.trans hB1.symm),
    im _ _ Ioo_subset_Icc_self Ioo_subset_Icc_self (hA2.trans hB2.symm), ?_, ?_⟩
  · linarith [(hsc hl).1]
  · linarith [(hsc hd).2]
  · rcases hA3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hB3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨hm hl' hl (h1.trans h3.symm), hm hd' hd (h2.trans h4.symm)⟩
    · exact Or.inr ⟨hm hl' hd (h1.trans h4.symm), hm hd' hl (h2.trans h3.symm)⟩
    · exact Or.inr ⟨hm hl' hd (h1.trans h4.symm), hm hd' hl (h2.trans h3.symm)⟩
    · exact Or.inl ⟨hm hl' hl (h1.trans h3.symm), hm hd' hd (h2.trans h4.symm)⟩
  · have hxA : θ (a x) ∈ Ioo α' β' := hA2 ▸ ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
    have h1 : Tendsto θ (𝓝[flat L.trace] (a x)) (𝓝 (θ (a x))) :=
      (cθ (a x) hpN).mono_of_mem_nhdsWithin hN
    filter_upwards [hN, h1 (isOpen_Ioo.mem_nhds hxA)] with z hz hzθ
    rw [mem_preimage, ← hA2] at hzθ
    obtain ⟨t, ht, hθ⟩ := hzθ
    exact ⟨t, ht, iθ (hrN (hsr (Ioo_subset_Icc_self ht))) hz hθ⟩

end CriticalFK.P1048

#print axioms CriticalFK.P1048.match_arcs
