import CriticalFK.P225LocalGo

/-!
# P225: two samples follow each other until the first one leaves the region

`follow_exit`: two samples of the set of `localGo` whose fields agree in a chart `Φ` of the region `W ∪ J`, with a common
root, run together until the first path is at a point outside `W ∪ J` (or ends).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal ENNReal

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol StS Match)

/-- What `localGo` gives for a set of samples. -/
def GoSet (k : ℝ) (E : Set StS) : Prop :=
  ∀ w v X Y g h, (w, (X, g)) ∈ E → (v, (Y, h)) ∈ E → ∀ Φ a W J, Match k w v g h Φ a W J →
  ((0 : ℝ) ∈ J → Φ 0 = 0 → openingWord w = openingWord v → ∃ o ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 o)) ∧
  ∀ o ∈ Ioo (0 : ℝ) 1, ∀ o₁ ∈ Ioo (0 : ℝ) o, ∀ σ, Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc o₁ o) →
    ∃ o₂ ∈ Ioo o 1, ∃ σ', EqOn σ' σ (Icc o₁ o) ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ' (Icc o₁ o₂)

variable {Φ : ℂ → ℂ} {R : Set ℂ} {X Y : Stage}

theorem Fol.mono {σ : ℝ → ℝ} {I I' : Set ℝ} (h : Fol Φ R X Y σ I) (hI : I' ⊆ I) : Fol Φ R X Y σ I' :=
  ⟨h.1.mono hI, h.2.1.mono hI, h.2.2.1.mono_left hI, fun u hu => h.2.2.2 u (hI hu)⟩

theorem Fol.congr {σ σ' : ℝ → ℝ} {I : Set ℝ} (h : Fol Φ R X Y σ I) (he : EqOn σ' σ I) : Fol Φ R X Y σ' I :=
  ⟨h.1.congr he, h.2.1.congr he.symm, h.2.2.1.congr he.symm, fun u hu => by rw [he hu]; exact h.2.2.2 u hu⟩

/-- The clock is determined, if the second path is simple. -/
theorem Fol.unique {σ σ' : ℝ → ℝ} {I I' : Set ℝ} (hY : InjOn Y.path.run (Icc 0 1)) (h : Fol Φ R X Y σ I)
    (h' : Fol Φ R X Y σ' I') {u : ℝ} (hu : u ∈ I) (hu' : u ∈ I') : σ u = σ' u := by
  obtain ⟨z, -, h1, h2⟩ := h.2.2.2 u hu
  obtain ⟨z', -, h1', h2'⟩ := h'.2.2.2 u hu'
  have e : z = z' := OnePoint.coe_injective (h1.symm.trans h1')
  exact hY (Ico_subset_Icc_self (h.2.2.1 hu)) (Ico_subset_Icc_self (h'.2.2.1 hu')) (h2.trans (e ▸ h2'.symm))

theorem run_cont (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

/-- Two clocks which agree at the common point are glued. -/
theorem Fol.glue {σ σ' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h : Fol Φ R X Y σ (Icc a b))
    (h' : Fol Φ R X Y σ' (Icc b c)) (he : σ b = σ' b) :
    Fol Φ R X Y (fun u => if u ≤ b then σ u else σ' u) (Icc a c) := by
  have hr : ∀ u ∈ Icc b c, (if u ≤ b then σ u else σ' u) = σ' u := fun u hu => by
    split_ifs with hu'
    · rw [le_antisymm hu' hu.1, he]
    · rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (h.1.congr fun u hu => ite_eq_left hu.2).union_of_isClosed (h'.1.congr hr) isClosed_Icc isClosed_Icc
  · intro u hu v hv huv
    rcases le_or_gt v b with hvb | hvb
    · simp only [ite_eq_left hvb, ite_eq_left (huv.le.trans hvb)]
      exact h.2.1 ⟨hu.1, huv.le.trans hvb⟩ ⟨hv.1, hvb⟩ huv
    · rcases le_or_gt u b with hub | hub
      · simp only [ite_eq_left hub, ite_eq_right (not_le.2 hvb)]
        calc σ u ≤ σ b := h.2.1.monotoneOn ⟨hu.1, hub⟩ ⟨hab, le_rfl⟩ hub
          _ = σ' b := he
          _ < σ' v := h'.2.1 ⟨le_rfl, hbc⟩ ⟨hvb.le, hv.2⟩ hvb
      · simp only [ite_eq_right (not_le.2 hvb), ite_eq_right (not_le.2 hub)]
        exact h'.2.1 ⟨hub.le, hu.2⟩ ⟨hvb.le, hv.2⟩ huv
  · intro u hu
    dsimp only
    split_ifs with hub
    · exact h.2.2.1 ⟨hu.1, hub⟩
    · exact h'.2.2.1 ⟨(not_le.1 hub).le, hu.2⟩
  · intro u hu
    dsimp only
    split_ifs with hub
    · exact h.2.2.2 u ⟨hu.1, hub⟩
    · exact h'.2.2.2 u ⟨(not_le.1 hub).le, hu.2⟩

/-- **A limit of common starts is a common start**, if the first path is then in the region. -/
theorem Fol.close {σ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hY1 : Y.path.run 1 = pole)
    (hΦ : ContinuousOn Φ R) (h : Fol Φ R X Y σ (Ico 0 r)) {z : ℂ} (hz : z ∈ R) (hX : X.path.run r = pt z) :
    ∃ σ', EqOn σ' σ (Ico 0 r) ∧ Fol Φ R X Y σ' (Icc 0 r) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hne : (σ '' Ico 0 r).Nonempty := ⟨σ 0, 0, ⟨le_rfl, hr⟩, rfl⟩
  have hbd : BddAbove (σ '' Ico 0 r) := ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact (h3 hu).2.le⟩
  set s := sSup (σ '' Ico 0 r) with hs
  have hle : ∀ u ∈ Ico 0 r, σ u ≤ s := fun u hu => le_csSup hbd ⟨u, hu, rfl⟩
  have hlt : ∀ u ∈ Ico 0 r, σ u < s := fun u hu => by
    obtain ⟨v, hv1, hv2⟩ := exists_between hu.2
    have hv : v ∈ Ico 0 r := ⟨hu.1.trans hv1.le, hv2⟩
    exact (h2 hu hv hv1).trans_le (hle v hv)
  have hs1 : s ≤ 1 := csSup_le hne (by rintro _ ⟨u, hu, rfl⟩; exact (h3 hu).2.le)
  have hs0 : 0 ≤ s := (h3 ⟨le_rfl, hr⟩).1.trans (hle 0 ⟨le_rfl, hr⟩)
  have ht : Tendsto σ (𝓝[<] r) (𝓝 s) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, hbu⟩ := exists_lt_of_lt_csSup hne hb
      filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
      exact hbu.trans (h2 hu ⟨hu.1.trans hv.1.le, hv.2⟩ hv.1)
    · filter_upwards [Ioo_mem_nhdsLT hr] with v hv
      exact (hle v ⟨hv.1.le, hv.2⟩).trans_lt hb
  choose! ζ hζR hζX hζY using h4
  have hζ : Tendsto ζ (𝓝[<] r) (𝓝[R] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h5 : Tendsto X.path.run (𝓝[<] r) (𝓝 (pt z)) := hX ▸ (run_cont _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff).2 (h5.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT hr] with v hv using hζX v ⟨hv.1.le, hv.2⟩
    · filter_upwards [Ioo_mem_nhdsLT hr] with v hv using hζR v ⟨hv.1.le, hv.2⟩
  have hYs : Y.path.run s = pt (Φ z) := by
    refine tendsto_nhds_unique (((run_cont Y.path).continuousAt.tendsto.comp ht)) ?_
    have h6 : Tendsto (fun u => pt (Φ (ζ u))) (𝓝[<] r) (𝓝 (pt (Φ z))) :=
      (OnePoint.continuous_coe.tendsto _).comp ((hΦ z hz).tendsto.comp hζ)
    refine h6.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hr] with v hv using (hζY v ⟨hv.1.le, hv.2⟩).symm
  have hs2 : s < 1 := lt_of_le_of_ne hs1 fun e => by
    rw [e, hY1] at hYs
    exact OnePoint.infty_ne_coe _ hYs
  refine ⟨fun u => if u < r then σ u else s, fun u hu => ite_eq_left hu.2, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases hu.2.lt_or_eq with hur | rfl
    · have h7 : ContinuousWithinAt σ (Icc 0 r) u :=
        (h1 u ⟨hu.1, hur⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio r, isOpen_Iio, hur, fun v hv => ⟨hv.2.1, hv.1⟩⟩)
      refine h7.congr_of_eventuallyEq ?_ (ite_eq_left hur)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hur)] with v hv using ite_eq_left hv
    · have e : Icc 0 u = insert u (Ico 0 u) := by rw [insert_eq, union_comm, Ico_union_right hr.le]
      rw [e, continuousWithinAt_insert_self]
      show Tendsto _ _ _
      simp only [lt_irrefl, ite_false]
      refine Tendsto.congr' ?_ (ht.mono_left (nhdsWithin_mono _ fun v hv => hv.2))
      filter_upwards [self_mem_nhdsWithin] with v hv using (ite_eq_left hv.2).symm
  · intro u hu v hv huv
    have hur : u < r := huv.trans_le hv.2
    dsimp only
    rw [ite_eq_left hur]
    split_ifs with hvr
    · exact h2 ⟨hu.1, hur⟩ ⟨hv.1, hvr⟩ huv
    · exact hlt u ⟨hu.1, hur⟩
  · intro u hu
    dsimp only
    split_ifs with hur
    · exact h3 ⟨hu.1, hur⟩
    · exact ⟨hs0, hs2⟩
  · intro u hu
    dsimp only
    split_ifs with hur
    · exact ⟨ζ u, hζR u ⟨hu.1, hur⟩, hζX u ⟨hu.1, hur⟩, hζY u ⟨hu.1, hur⟩⟩
    · have : u = r := le_antisymm hu.2 (not_lt.1 hur)
      exact ⟨z, hz, this ▸ hX, hYs⟩

/-- **Two samples follow each other until the first path is outside the region, or ends.** -/
theorem follow_exit {k : ℝ} {E : Set StS} (hE : GoSet k E) {w v : Word} {g h : HField}
    (hX : (w, (X, g)) ∈ E) (hYE : (v, (Y, h)) ∈ E) (hY : InjOn Y.path.run (Icc 0 1)) (hY1 : Y.path.run 1 = pole)
    {a : ℂ → ℝ} {W : Set ℂ} {J : Set ℝ} (M : Match k w v g h Φ a W J) (h0 : (0 : ℝ) ∈ J) (h00 : Φ 0 = 0)
    (ho : openingWord w = openingWord v) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Ico 0 r) ∧
      (r = 1 ∨ X.path.run r ∉ pt '' (W ∪ Complex.ofReal '' J)) := by
  classical
  obtain ⟨hstart, hgo⟩ := hE w v X Y g h hX hYE Φ a W J M
  obtain ⟨o, ho, σ₀, hσ₀, hF₀⟩ := hstart h0 h00 ho
  let S : Set ℝ := {r | r ∈ Ioo (0 : ℝ) 1 ∧ ∃ σ, Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 r)}
  have hoS : o ∈ S := ⟨ho, σ₀, hF₀⟩
  have hbd : BddAbove S := ⟨1, fun r hr => hr.1.2.le⟩
  set r := sSup S with hr
  have hor : o ≤ r := le_csSup hbd hoS
  have hr0 : 0 < r := ho.1.trans_le hor
  have hr1 : r ≤ 1 := csSup_le ⟨o, hoS⟩ fun r hr => hr.1.2.le
  have hex : ∀ u ∈ Ico 0 r, ∃ s ∈ S, u < s := fun u hu => exists_lt_of_lt_csSup ⟨o, hoS⟩ hu.2
  choose! e heS hue using hex
  choose! τ hτ using fun s (hs : s ∈ S) => hs.2
  let σ : ℝ → ℝ := fun u => τ (e u) u
  have hσ : ∀ s ∈ S, EqOn σ (τ s) (Icc 0 s ∩ Ico 0 r) := fun s hs u hu =>
    Fol.unique hY (hτ _ (heS u hu.2)) (hτ s hs) ⟨hu.2.1, (hue u hu.2).le⟩ hu.1
  have hF : Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Ico 0 r) := by
    refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · have h1 := (hτ _ (heS u hu)).1 u ⟨hu.1, (hue u hu).le⟩
      have hn : Icc 0 (e u) ∈ 𝓝[Ico 0 r] u :=
        mem_nhdsWithin.2 ⟨Iio (e u), isOpen_Iio, hue u hu, fun v hv => ⟨hv.2.1, le_of_lt hv.1⟩⟩
      refine (h1.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq ?_ rfl
      filter_upwards [hn, self_mem_nhdsWithin] with v hv hv' using hσ _ (heS u hu) ⟨hv, hv'⟩
    · have hs := heS v hv
      rw [hσ _ hs ⟨⟨hu.1, huv.le.trans (hue v hv).le⟩, hu⟩, hσ _ hs ⟨⟨hv.1, (hue v hv).le⟩, hv⟩]
      exact (hτ _ hs).2.1 ⟨hu.1, huv.le.trans (hue v hv).le⟩ ⟨hv.1, (hue v hv).le⟩ huv
    · exact (hτ _ (heS u hu)).2.2.1 ⟨hu.1, (hue u hu).le⟩
    · exact (hτ _ (heS u hu)).2.2.2 u ⟨hu.1, (hue u hu).le⟩
  have hσ0 : σ 0 = 0 := (Fol.unique hY hF hF₀ ⟨le_rfl, hr0⟩ ⟨le_rfl, ho.1.le⟩).trans hσ₀
  refine ⟨r, ⟨hr0, hr1⟩, σ, hσ0, hF, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, z, hz, hzX⟩ := hcon
  have hrlt : r < 1 := lt_of_le_of_ne hr1 hne
  obtain ⟨σ₁, he₁, hF₁⟩ := Fol.close hr0 hY1 M.cont hF hz hzX.symm
  have hm : r / 2 ∈ Ioo 0 r := ⟨by linarith, by linarith⟩
  obtain ⟨o₂, ho₂, σ₂, he₂, hF₂⟩ := hgo r ⟨hr0, hrlt⟩ (r/2) hm σ₁ (Fol.mono hF₁ (Icc_subset_Icc hm.1.le le_rfl))
  have hF₃ := Fol.glue hm.1.le (hm.2.le.trans ho₂.1.le) (Fol.mono hF₁ (Icc_subset_Icc le_rfl hm.2.le)) hF₂
    (he₂ ⟨le_rfl, hm.2.le⟩).symm
  exact absurd (le_csSup hbd (show o₂ ∈ S from ⟨⟨hr0.trans ho₂.1, ho₂.2⟩, _, hF₃⟩)) (not_le.2 ho₂.1)

end CriticalFK.P225
