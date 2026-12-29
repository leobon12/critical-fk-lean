import CriticalFK.P863Arc

/-! P863: a regular Jordan trace has only countably many bad parameters. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint

namespace CriticalFK.P863
open ST3

variable {η : ParametrizedLoop}

/-- Regular traces have few bad parameters. -/
theorem countable_of_regular (hη : Function.Injective η)
    (h : P614.Regular (pt ⁻¹' range η)) : {t | (η, t) ∈ Bad}.Countable := by
  obtain ⟨-, e, he, hloc⟩ := h
  refine (countable_params hη ((he.image pt).union (countable_singleton pole))).mono ?_
  intro t ht
  by_contra hne
  have hne' : η (t : LoopCircle) ∉ pt '' e ∧ η (t : LoopCircle) ≠ pole :=
    ⟨fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
  have hx : pt (vv η t) = η (t : LoopCircle) := pt_value hne'.2
  obtain ⟨U, hU, hxU, hmild⟩ := hloc (vv η t)
    ⟨⟨_, hx.symm⟩, fun h => hne'.1 ⟨_, h, hx⟩⟩
  have hO : IsOpen ((fun s : ℝ => η (s : LoopCircle)) ⁻¹' (pt '' U)) :=
    (OnePoint.isOpenMap_coe _ hU).preimage (η.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO t ⟨_, hxU, hx⟩
  have hr : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t - min δ (1 / 2) < t by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + min δ (1 / 2) by linarith)
  have hd1 := min_le_left δ (1 / 2 : ℝ)
  have hd2 := min_le_right δ (1 / 2 : ℝ)
  have hsub : ∀ s ∈ Icc (a : ℝ) b, η (s : LoopCircle) ∈ pt '' U := fun s hs =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hm : MapsTo η ((fun t : ℝ => (t : LoopCircle)) '' Icc (a : ℝ) b) {pole}ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hp
    obtain ⟨z, -, hz⟩ := hsub s hs
    exact OnePoint.coe_ne_infty z (hz.trans hp)
  have hab : (b : ℝ) < a + 1 := by linarith
  have hKU : vv η '' Icc (a : ℝ) b ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, he⟩ := hsub s hs
    rwa [← OnePoint.coe_injective (he.trans (pt_vv hm hs).symm)]
  have hKc : vv η '' Icc (a : ℝ) b ⊆ pt ⁻¹' range η := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, (pt_vv hm hs).symm⟩
  have hv := continuousOn_vv hm
  refine ht ⟨a, b, ha2, hb1, ⟨by exact_mod_cast ha2.trans hb1, by exact_mod_cast hab⟩, hm, ?_, ?_⟩
  · rw [piece_eq hm]
    exact measure_mono_null (subset_inter hKc hKU) hmild.area
  · obtain ⟨p, hp, C, D₀, hD₀, hc⟩ := hmild.count _ hKU (isCompact_Icc.image_of_continuousOn hv)
    refine rc_of_pc hv (injOn_vv hm hη hab) hp ⟨C, D₀, hD₀, fun D hD 𝒜 h𝒜 => hc D hD 𝒜 ?_⟩
    exact fun s hs => ⟨(h𝒜 s hs).1, subset_inter ((h𝒜 s hs).2.1.trans hKc) (h𝒜 s hs).2.1, (h𝒜 s hs).2.2⟩

end CriticalFK.P863
