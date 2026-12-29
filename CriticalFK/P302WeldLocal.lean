import CriticalFK.P302WeldPair
import CriticalFK.P295Image
import CriticalFK.P295Local

/-!
# P302: the calculus of the sets to which the welding theorem without H1 applies

`Mild Ω c` replaces `S45.Good Ω c`: arcs, area zero, `Count`. It passes to open subsets, to subarcs and to conformal images, and
`Mild.pair_at` is the local form of the welding theorem, for loops as well as for chords.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint CriticalFK.S45
open scoped ENNReal

namespace CriticalFK.P302

structure Mild (Ω c : Set ℂ) : Prop where
  arcs : Arcs Ω c
  area : volume (c ∩ Ω) = 0
  count : Count Ω c

theorem Nice.mild {t : Set ℂ} (h : Nice t) : Mild IGBlueprint.H t := ⟨h.arcs, h.area, h.count⟩

/-- Open subsets. -/
theorem Mild.mono {Ω Ω' c : Set ℂ} (h : Mild Ω c) (hΩ : Ω' ⊆ Ω) (ho : IsOpen Ω') : Mild Ω' c :=
  ⟨P296.arcs_mono h.arcs hΩ ho, measure_mono_null (inter_subset_inter_right _ hΩ) h.area, h.count.mono hΩ inter_subset_left⟩

/-- Subarcs, in the form of `S45.GoodPart`. -/
theorem Mild.part {Ω c a : Set ℂ} (h : Mild Ω c) (ha : a ⊆ c) (h1 : IsOpen (Ω \ a)) (h2 : IsOpen (Ω \ (c \ a))) : Mild Ω a := by
  refine ⟨⟨h1, fun x hx => ?_⟩, measure_mono_null (inter_subset_inter_left _ ha) h.area, h.count.mono Subset.rfl (inter_subset_left.trans ha)⟩
  obtain ⟨U, hU, ho, hxU, g, hg, hr⟩ := h.arcs.arc x ⟨ha hx.1, hx.2⟩
  obtain ⟨U', hU', ho', hx', g', hg', hr'⟩ := P295.arc_restrict hg hr ho h2 ⟨ha hx.1, hxU⟩ ⟨hx.2, fun h => h.2 hx.1⟩
  refine ⟨U', hU'.trans (inter_subset_left.trans hU), ho', hx', g', hg', hr'.trans ?_⟩
  refine Subset.antisymm (fun y hy => ⟨?_, hy.2⟩) (inter_subset_inter_left _ ha)
  by_contra hya
  exact (hU' hy.2).2.2 ⟨hy.1, hya⟩

/-- `Count` for conformal images. -/
theorem Count.image {Ω c : Set ℂ} {f : ℂ → ℂ} (h : Count Ω c) (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hi : InjOn f Ω) :
    Count (f '' Ω) (f '' (c ∩ Ω)) := by
  classical
  intro K' hK' hKc'
  set g := Function.invFunOn f Ω with hg
  have hgd : DifferentiableOn ℂ g (f '' Ω) := Lib.N79_1Ring.differentiableOn_invFunOn hΩ hf hi
  have hgf : ∀ x ∈ Ω, g (f x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  set K := g '' K' with hK
  have hKc : IsCompact K := hKc'.image_of_continuousOn (hgd.continuousOn.mono hK')
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hK' hw
    rwa [hgf x hx]
  have hfg : ∀ w ∈ K', f (g w) = w := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hK' hw
    rw [hgf x hx]
  have hgi : InjOn g K' := fun x hx y hy hxy => by rw [← hfg x hx, ← hfg y hy, hxy]
  obtain ⟨p, hp, C, D₀, hD₀, h1⟩ := h K hKΩ hKc
  obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L f K := by
    refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc fun x hx => ?_
    obtain ⟨L, t, ht, hL⟩ := (((hf.contDiffOn hΩ) x (hKΩ hx)).contDiffAt (hΩ.mem_nhds (hKΩ hx))).exists_lipschitzOnWith (𝕂 := ℂ)
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  have hL0 : (0 : ℝ) < L + 1 := by positivity
  refine ⟨p, hp, C * ((L : ℝ) + 1) ^ p, D₀, hD₀, fun D hD 𝒜 h𝒜 hdis => ?_⟩
  have hD0 : 0 < D := hD.1
  have hsub : ∀ a ∈ 𝒜, a ⊆ K' := fun a ha => (h𝒜 a ha).2.1.trans inter_subset_right
  have him : ∀ a ∈ 𝒜, f '' (g '' a) = a := by
    intro a ha
    rw [image_image]
    exact (image_congr fun w hw => hfg w (hsub a ha hw)).trans (image_id' a)
  have hdj : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → Disjoint (g '' a) (g '' b) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := hgi (hsub b hb hy) (hsub a ha hx) hxy
    exact Set.disjoint_left.1 (hdis ha hb hab) hx hy
  have hinj : InjOn (fun a : Set ℂ => g '' a) (𝒜 : Set (Set ℂ)) := by
    intro a ha b hb hab
    rw [← him a ha, ← him b hb]; exact congrArg (f '' ·) hab
  rw [← Finset.card_image_of_injOn hinj]
  refine (h1 (D / (L + 1)) ⟨by positivity, (div_le_self hD0.le (by linarith [L.coe_nonneg])).trans_lt hD.2⟩ _ ?_ ?_).trans (le_of_eq ?_)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨(h𝒜 a ha).1.image g (hgd.continuousOn.mono ((hsub a ha).trans hK')), ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨⟨x, hx, rfl⟩, hwK⟩ := (h𝒜 a ha).2.1 hw
      exact ⟨by rw [hgf x hx.2]; exact hx.1, _, hwK, rfl⟩
    · have h2 : diam a ≤ L * diam (g '' a) := by
        conv_lhs => rw [← him a ha]
        refine diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hs : g '' a ⊆ K := image_mono (hsub a ha)
        exact (hL.dist_le_mul x (hs hx) y (hs hy)).trans (mul_le_mul_of_nonneg_left
          (dist_le_diam_of_mem (hKc.isBounded.subset hs) hx hy) L.coe_nonneg)
      rw [div_le_iff₀ hL0]
      nlinarith [(h𝒜 a ha).2.2, diam_nonneg (s := g '' a)]
  · intro b₁ hb₁ b₂ hb₂ hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₁)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb₂)
    exact hdj a ha b hb fun h => hne (by rw [h])
  · rw [Real.div_rpow hD0.le hL0.le, Real.rpow_neg hL0.le, div_inv_eq_mul]; ring

/-- Conformal images, in the form of `S45.GoodImage`. -/
theorem Mild.image {Ω c : Set ℂ} {f : ℂ → ℂ} (h : Mild Ω c) (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hi : InjOn f Ω) :
    Mild (f '' Ω) (f '' (c ∩ Ω)) := by
  refine ⟨P295.arcs_image hΩ hf hi h.arcs, ?_, h.count.image hΩ hf hi⟩
  refine measure_mono_null inter_subset_left ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((hf.mono inter_subset_right).restrictScalars ℝ) h.area

/-- **The welding theorem at a point**, for any two mild sets (chords, loops off their double points, their images). -/
theorem Mild.pair_at {Ω Ω' U c c' : Set ℂ} {S : ℂ → ℂ} (hc : Mild Ω c) (hc' : Mild Ω' c') (hU : U ⊆ Ω)
    (ho : IsOpen U) (hS : ContinuousOn S U) (hi : InjOn S U) (hm : MapsTo S (U ∩ c) c')
    (hd : DifferentiableOn ℂ S (U \ c)) {x : ℂ} (hx : x ∈ c ∩ U) (hxS : S x ∈ Ω') : DifferentiableAt ℂ S x := by
  obtain ⟨V, hV, hoV, hxV, hVS, e⟩ := P296.patch (P296.arcs_mono hc.arcs hU ho) hc'.arcs hS hi hm ho hx hxS
  have hs : Fit V c S := by
    refine ⟨hoV, hS.mono hV, hi.mono hV, hd.mono (sdiff_subset_sdiff_left hV), P296.arcs_mono hc.arcs (hV.trans hU) hoV,
      measure_mono_null (inter_subset_inter_right _ (hV.trans hU)) hc.area,
      hc.count.mono (hV.trans hU) inter_subset_left, ?_⟩
    rw [e]
    exact hc'.count.mono hVS (inter_subset_left.trans inter_subset_left)
  exact hs.differentiableOn.differentiableAt (hoV.mem_nhds hxV)

end CriticalFK.P302
