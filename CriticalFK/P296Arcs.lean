import CriticalFK.S45Statements
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N17_2Window

/-! # P296: arcs. Restriction of good curves to open subsets; the trace of a simple chord is a family of arcs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint CriticalFK.S45

namespace CriticalFK.P296

/-- The line as an open interval. -/
theorem exists_line (t : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ e : ℝ → ℝ, IsOpenEmbedding e ∧ range e = ball t δ := by
  let e := OpenPartialHomeomorph.univBall t δ
  refine ⟨e, e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source t δ), ?_⟩
  rw [← image_univ, ← OpenPartialHomeomorph.univBall_source t δ, e.image_source_eq_target]
  exact OpenPartialHomeomorph.univBall_target t hδ

/-- Families of arcs restrict to open subsets. -/
theorem arcs_mono {Ω Ω' c : Set ℂ} (h : Arcs Ω c) (hΩ : Ω' ⊆ Ω) (ho : IsOpen Ω') : Arcs Ω' c where
  closed := by
    have : Ω' \ c = Ω' ∩ (Ω \ c) := by
      ext z; exact ⟨fun hz => ⟨hz.1, hΩ hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩
    rw [this]; exact ho.inter h.closed
  arc := by
    rintro x ⟨hxc, hxΩ⟩
    obtain ⟨U, -, hU, hxU, g, hg, hr⟩ := h.arc x ⟨hxc, hΩ hxΩ⟩
    obtain ⟨t, rfl⟩ : x ∈ range g := hr ▸ ⟨hxc, hxU⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hg.continuous) t hxΩ
    obtain ⟨e, he, her⟩ := exists_line t hδ
    obtain ⟨W, hW, hWe⟩ := hg.isInducing.isOpen_iff.1 (isOpen_ball (x := t) (ε := δ))
    have ht : t ∈ g ⁻¹' W := hWe ▸ mem_ball_self hδ
    refine ⟨U ∩ Ω' ∩ W, fun z hz => hz.1.2, (hU.inter ho).inter hW, ⟨⟨hxU, hxΩ⟩, ht⟩, g ∘ e, hg.comp he.isEmbedding, ?_⟩
    rw [range_comp, her]
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h1 : g s ∈ c ∩ U := hr ▸ mem_range_self s
      exact ⟨h1.1, ⟨h1.2, hb hs⟩, (hWe ▸ hs : s ∈ g ⁻¹' W)⟩
    · rintro ⟨hz, ⟨hzU, -⟩, hzW⟩
      obtain ⟨s, rfl⟩ : z ∈ range g := hr ▸ ⟨hz, hzU⟩
      exact ⟨s, hWe ▸ hzW, rfl⟩

/-- H1 restricts to open subsets. -/
theorem h1_inter {Ω Ω' c : Set ℂ} (h : H1on Ω c) (hΩ : Ω' ⊆ Ω) (ho : IsOpen Ω') : H1on Ω' (c ∩ Ω') := by
  intro K hK hc β hβ
  obtain ⟨M, δ₀, h0, hs⟩ := h K (hK.trans hΩ) hc β hβ
  obtain ⟨δ₁, h1, hb⟩ := hc.exists_thickening_subset_open ho hK
  have h2 : (0 : ℝ) < min (min δ₀ 1) (δ₁ ^ β⁻¹) := lt_min (lt_min h0 one_pos) (Real.rpow_pos_of_pos h1 _)
  refine ⟨M, _, h2, fun ε hε z hz => ?_⟩
  have h3 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h4 : ε ^ β < δ₁ := by
    have := Real.rpow_lt_rpow hε.1.le (hε.2.trans_le (min_le_right _ _)) hβ.1
    rwa [← Real.rpow_mul h1.le, inv_mul_cancel₀ hβ.1.ne', Real.rpow_one] at this
  have h5 : ε < ε ^ β := by simpa using Real.rpow_lt_rpow_of_exponent_gt hε.1 h3 hβ.2
  have h6 : ball z (ε ^ β) ⊆ Ω' := fun w hw => hb (mem_thickening_iff.2 ⟨z, hz, (mem_ball.1 hw).trans h4⟩)
  have e : strands (c ∩ Ω') z ε (ε ^ β) = strands c z ε (ε ^ β) := by
    unfold strands piece
    rw [inter_assoc, inter_assoc, inter_eq_self_of_subset_right h6,
      inter_eq_self_of_subset_right ((closedBall_subset_ball h5).trans h6)]
  rw [e]
  exact hs ε ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩ z hz

theorem dim_inter {Ω Ω' c : Set ℂ} (h : BoxDim Ω c) (hΩ : Ω' ⊆ Ω) : BoxDim Ω' (c ∩ Ω') := by
  intro K hK hc
  have e : c ∩ Ω' ∩ K = c ∩ K := by rw [inter_assoc, inter_eq_self_of_subset_right hK]
  rw [e]; exact h K (hK.trans hΩ) hc

/-! ## Chords -/

theorem mem_H {z : ℂ} : z ∈ H ↔ 0 < z.im := Iff.rfl

theorem isEmbedding_pt : IsEmbedding pt := OnePoint.isOpenEmbedding_coe.isEmbedding

/-- The finite trace of a chord lies in the closed half-plane. -/
theorem im_nonneg {c : Curve} (hc : halfChord c) {z : ℂ} (hz : z ∈ c.finiteTrace) : 0 ≤ z.im := by
  have h1 : z ∈ pt ⁻¹' closure (pt '' H) := hc.2.2 hz
  rw [← isEmbedding_pt.isInducing.closure_eq_preimage_closure_image] at h1
  exact closure_minimal (fun w hw => (mem_H.1 hw).le) (isClosed_le continuous_const Complex.continuous_im) h1

theorem arcsChord : ArcsChord := by
  intro c hs hc
  refine ⟨QuantumZipper.isOpen_H.sdiff (Lib.ChartChoice.isClosed_finiteTrace c), ?_⟩
  rintro x ⟨⟨t, ht, htx⟩, hxH⟩
  have hrun : Continuous c.run := Lib.N17_2Window.continuous_run c
  have h0 : c.run 0 = pt 0 := hc.1
  have h1 : c.run 1 = pole := hc.2.1
  have ht0 : t ≠ 0 := by
    rintro rfl
    have : (0 : ℂ) = x := isEmbedding_pt.injective (h0.symm.trans htx)
    rw [← this] at hxH; exact lt_irrefl _ (mem_H.1 hxH)
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact OnePoint.infty_ne_coe x (h1.symm.trans htx)
  have hoH : IsOpen (pt '' H) := OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H
  have hV : IsOpen (Ioo (0 : ℝ) 1 ∩ c.run ⁻¹' (pt '' H)) := isOpen_Ioo.inter (hoH.preimage hrun)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hV t
    ⟨⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩, x, hxH, htx.symm⟩
  obtain ⟨e, he, her⟩ := exists_line t hδ
  have hem : ∀ s, e s ∈ ball t δ := fun s => her ▸ mem_range_self s
  have hel : ∀ s, ∃ z ∈ H, pt z = c.run (e s) := fun s => (hb (hem s)).2
  choose g hgH hg using hel
  -- the trace is an arc
  have hE : IsEmbedding (fun s : Icc (0 : ℝ) 1 => c.run s) :=
    ((hrun.comp continuous_subtype_val).isClosedEmbedding
      (fun a b hab => Subtype.ext (hs a.2 b.2 hab))).isEmbedding
  let e' : ℝ → Icc (0 : ℝ) 1 := fun s => ⟨e s, Ioo_subset_Icc_self (hb (hem s)).1⟩
  have he' : IsEmbedding e' := by
    refine IsEmbedding.of_comp (he.continuous.subtype_mk _) continuous_subtype_val ?_
    exact he.isEmbedding
  have hgE : IsEmbedding g := by
    refine (isEmbedding_pt.of_comp_iff).1 ?_
    have : pt ∘ g = (fun s : Icc (0 : ℝ) 1 => c.run s) ∘ e' := funext hg
    rw [this]; exact hE.comp he'
  have hcl : IsClosed (pt ⁻¹' (c.run '' (Icc 0 1 \ ball t δ))) :=
    ((isCompact_Icc.diff isOpen_ball).image hrun).isClosed.preimage isEmbedding_pt.continuous
  refine ⟨H \ pt ⁻¹' (c.run '' (Icc 0 1 \ ball t δ)), sdiff_subset, QuantumZipper.isOpen_H.sdiff hcl, ⟨hxH, ?_⟩, g, hgE, ?_⟩
  · rintro ⟨s, ⟨hs1, hs2⟩, hsx⟩
    exact hs2 (hs hs1 ht (hsx.trans htx.symm) ▸ mem_ball_self hδ)
  · ext z
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨⟨e s, (e' s).2, (hg s).symm⟩, hgH s, ?_⟩
      rintro ⟨r, ⟨hr1, hr2⟩, hrs⟩
      exact hr2 (hs hr1 (e' s).2 (hrs.trans (hg s)) ▸ hem s)
    · rintro ⟨⟨s, hs1, hsz⟩, -, hn⟩
      have hsb : s ∈ ball t δ := by
        by_contra k; exact hn ⟨s, ⟨hs1, k⟩, hsz⟩
      obtain ⟨r, rfl⟩ : s ∈ range e := her ▸ hsb
      exact ⟨r, isEmbedding_pt.injective ((hg r).trans hsz)⟩

theorem ArcsChord_of : CriticalFK.S45.ArcsChord := arcsChord

end CriticalFK.P296
