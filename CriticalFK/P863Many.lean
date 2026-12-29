import CriticalFK.P863Arc

/-! P863: a loop with countably many bad parameters has a regular trace. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint

namespace CriticalFK.P863
open ST3

variable {η : ParametrizedLoop}

/-- An open parameter interval is an embedded line. -/
theorem exists_embedding {v : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hv : ContinuousOn v (Icc a b))
    (hi : InjOn v (Icc a b)) : ∃ g : ℝ → ℂ, IsEmbedding g ∧ range g = v '' Ioo a b := by
  obtain ⟨e, he, hr⟩ := P296.exists_line ((a + b) / 2) (show 0 < (b - a) / 2 by linarith)
  have hr' : range e = Ioo a b := by
    rw [hr, Real.ball_eq_Ioo]
    congr 1 <;> ring
  have hm : ∀ t, e t ∈ Icc a b := fun t => Ioo_subset_Icc_self (hr' ▸ mem_range_self t)
  have h1 : IsEmbedding ((Icc a b).domRestrict v) :=
    (hv.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hi)).isEmbedding
  refine ⟨(Icc a b).domRestrict v ∘ codRestrict e _ hm, h1.comp (he.isEmbedding.codRestrict _ hm), ?_⟩
  rw [← hr', ← range_comp]
  rfl

/-- Few bad parameters make the trace regular. -/
theorem regular_of_countable (hη : Function.Injective η)
    (h : {t | (η, t) ∈ Bad}.Countable) : P614.Regular (pt ⁻¹' range η) := by
  have hcl : IsClosed (pt ⁻¹' range η) :=
    (isCompact_range η.continuous).isClosed.preimage OnePoint.continuous_coe
  refine ⟨hcl, pt ⁻¹' ((fun t : ℝ => η (t : LoopCircle)) '' {t | (η, t) ∈ Bad}),
    (h.image _).preimage OnePoint.coe_injective, ?_⟩
  rintro x ⟨⟨s, hs⟩, hxe⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective s
  change η (t : LoopCircle) = pt x at hs
  have hgood : ∃ a b : ℚ, (a : ℝ) < t ∧ t < b ∧ OK η a b := by
    by_contra hb
    exact hxe ⟨t, hb, hs⟩
  obtain ⟨a, b, hat, htb, ⟨-, hab'⟩, hm, harea, hrc⟩ := hgood
  have hab : (b : ℝ) < a + 1 := by exact_mod_cast hab'
  have hv := continuousOn_vv hm
  have hi := injOn_vv hm hη hab
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hinj : ∀ s ∈ Ico (a : ℝ) (a + 1), ∀ u ∈ Ico (a : ℝ) (a + 1),
      η (s : LoopCircle) = η (u : LoopCircle) → s = u := fun s hs u hu he =>
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (a : ℝ)) hs hu).1 (hη he)
  let R : Set Sph := η '' ((fun t : ℝ => (t : LoopCircle)) '' Icc (b : ℝ) (a + 1))
  have hper : ((a : ℝ) + 1 : ℝ) = ((a : ℝ) : LoopCircle) := AddCircle.coe_add_period 1 (a : ℝ)
  -- the open arc does not meet the closed complementary arc
  have hR : ∀ s ∈ Ioo (a : ℝ) b, η (s : LoopCircle) ∉ R := by
    rintro s hs ⟨_, ⟨u, hu, rfl⟩, he⟩
    change η (u : LoopCircle) = η (s : LoopCircle) at he
    have hs' : s ∈ Ico (a : ℝ) (a + 1) := ⟨hs.1.le, hs.2.trans hab⟩
    rcases hu.2.eq_or_lt with h1 | h1
    · rw [h1, hper] at he
      exact hs.1.ne (hinj a ⟨le_rfl, by linarith⟩ s hs' he)
    · have := hinj u ⟨(hat.trans htb).le.trans hu.1, h1⟩ s hs' he
      linarith [hu.1, hs.2]
  -- every other point of the loop lies on it
  have hcov : ∀ s : LoopCircle, η s ∉ R → ∃ u ∈ Ioo (a : ℝ) b, (u : LoopCircle) = s := by
    intro s hsR
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Ico (a : ℝ) (a + 1), (u : LoopCircle) = s :=
      ⟨AddCircle.equivIco 1 (a : ℝ) s, (AddCircle.equivIco 1 (a : ℝ) s).2, AddCircle.coe_equivIco⟩
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 fun he => hsR ?_, ?_⟩, rfl⟩
    · exact ⟨_, ⟨(a : ℝ) + 1, ⟨hab.le, le_rfl⟩, rfl⟩, by
        change η (((a : ℝ) + 1 : ℝ) : LoopCircle) = _
        rw [hper, he]⟩
    · by_contra hb
      exact hsR ⟨_, ⟨u, ⟨not_lt.1 hb, hu.2.le⟩, rfl⟩, rfl⟩
  have hU : IsOpen (pt ⁻¹' R)ᶜ :=
    (((isCompact_param _ _).image η.continuous).isClosed.preimage OnePoint.continuous_coe).isOpen_compl
  have htr : pt ⁻¹' range η ∩ (pt ⁻¹' R)ᶜ = vv η '' Ioo (a : ℝ) b := by
    ext z
    constructor
    · rintro ⟨⟨s, hz⟩, hzR⟩
      obtain ⟨u, hu, rfl⟩ := hcov s (fun hR' => hzR (show pt z ∈ R from hz ▸ hR'))
      exact ⟨u, hu, OnePoint.coe_injective ((pt_vv hm (Ioo_subset_Icc_self hu)).trans hz)⟩
    · rintro ⟨u, hu, rfl⟩
      have h1 := pt_vv hm (Ioo_subset_Icc_self hu)
      exact ⟨⟨_, h1.symm⟩, fun h2 => hR u hu (h1 ▸ h2)⟩
  refine ⟨(pt ⁻¹' R)ᶜ, hU, fun h2 => hR t ⟨hat, htb⟩ (hs ▸ h2), ⟨hU.sdiff hcl, ?_⟩, ?_, ?_⟩
  · rintro y ⟨hy, hyU⟩
    obtain ⟨g, hg, hr⟩ := exists_embedding (hat.trans htb) hv hi
    exact ⟨_, Subset.rfl, hU, hyU, g, hg, hr.trans htr.symm⟩
  · rw [htr]
    refine measure_mono_null (image_mono Ioo_subset_Icc_self) ?_
    rw [← piece_eq hm]
    exact harea
  · intro K hK _
    obtain ⟨p, hp, hc⟩ := pc_of_rc hv hi hrc
    refine ⟨p, hp, hc.mono ?_⟩
    exact (inter_subset_inter_right _ hK).trans (htr.subset.trans (image_mono Ioo_subset_Icc_self))

end CriticalFK.P863
