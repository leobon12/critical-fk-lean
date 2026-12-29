import CriticalFK.P296Arcs
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N11_4TfrDom
import QuantumZipper.Proofs.Zipper.FieldLawler4Arc
import QuantumZipper.Proofs.Zipper.WeldingUniqueness

/-! # P296: Theorem 1.2 from its steps; two good chords are a removable pair. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint CriticalFK.S45

namespace CriticalFK.P296

/-- **An injective map carries an arc onto an open part of an arc**: near `x` the image of `c` is all of `c'`. -/
theorem patch {U Ω' c c' : Set ℂ} {S : ℂ → ℂ} (ha : Arcs U c) (ha' : Arcs Ω' c') (hS : ContinuousOn S U)
    (hi : InjOn S U) (hm : MapsTo S (U ∩ c) c') (hoU : IsOpen U) {x : ℂ} (hx : x ∈ c ∩ U) (hxS : S x ∈ Ω') :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ S '' V ⊆ Ω' ∧ S '' (c ∩ V) = c' ∩ S '' V := by
  obtain ⟨U₁, hU₁, ho₁, hx₁, g, hg, hr⟩ := ha.arc x hx
  obtain ⟨U₂, hU₂, ho₂, hx₂, g', hg', hr'⟩ := ha'.arc (S x) ⟨hm ⟨hx.2, hx.1⟩, hxS⟩
  have hgU : ∀ t, g t ∈ c ∩ U₁ := fun t => hr ▸ mem_range_self t
  obtain ⟨t, rfl⟩ : x ∈ range g := hr ▸ ⟨hx.1, hx₁⟩
  have hSg : Continuous (S ∘ g) := hS.comp_continuous hg.continuous fun t => hU₁ (hgU t).2
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (ho₂.preimage hSg) t hx₂
  rw [Real.ball_eq_Ioo] at hb
  have hl : ∀ s, ∃ r, s ∈ Ioo (t - δ) (t + δ) → g' r = S (g s) := by
    intro s
    by_cases h : s ∈ Ioo (t - δ) (t + δ)
    · obtain ⟨r, h'⟩ : S (g s) ∈ range g' := hr' ▸ ⟨hm ⟨hU₁ (hgU s).2, (hgU s).1⟩, hb h⟩
      exact ⟨r, fun _ => h'⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose k hk using hl
  have hkc : ContinuousOn k (Ioo (t - δ) (t + δ)) := by
    rw [hg'.isInducing.continuousOn_iff]
    exact hSg.continuousOn.congr fun s hs => hk s hs
  have hki : InjOn k (Ioo (t - δ) (t + δ)) := by
    intro a ha b hb' hab
    have : S (g a) = S (g b) := by rw [← hk a ha, ← hk b hb', hab]
    exact hg.injective (hi (hU₁ (hgU a).2) (hU₁ (hgU b).2) this)
  obtain ⟨W, hW, hWe⟩ := hg'.isInducing.isOpen_iff.1 (QuantumZipper.FieldLawler.fl4_isOpen_image_Ioo hkc hki)
  have ht : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have key : ∀ s ∈ Ioo (t - δ) (t + δ), S (g s) ∈ W ∩ U₂ := fun s hs => by
    refine ⟨?_, hb hs⟩
    have : k s ∈ g' ⁻¹' W := hWe ▸ mem_image_of_mem k hs
    rw [← hk s hs]; exact this
  refine ⟨U₁ ∩ (U ∩ S ⁻¹' (W ∩ U₂)), fun z hz => hU₁ hz.1, ho₁.inter (hS.isOpen_inter_preimage hoU (hW.inter ho₂)),
    ⟨hx₁, hx.2, key t ht⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hU₂ hz.2.2.2
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hm ⟨hU₁ hz.2.1, hz.1⟩, z, hz.2, rfl⟩
    · rintro _ ⟨hp, z, hz, rfl⟩
      obtain ⟨r, hr2⟩ : S z ∈ range g' := hr' ▸ ⟨hp, hz.2.2.2⟩
      have : r ∈ g' ⁻¹' W := by rw [mem_preimage, hr2]; exact hz.2.2.1
      rw [hWe] at this
      obtain ⟨s, hs, rfl⟩ := this
      exact ⟨g s, ⟨(hgU s).1, (hgU s).2, hU₁ (hgU s).2, key s hs⟩, (hk s hs).symm.trans hr2⟩

/-- At a point of `c` whose image is in the good domain of `c'`, the map is holomorphic. -/
theorem diffAt (h : U1) {Ω Ω' U c c' : Set ℂ} {S : ℂ → ℂ} (hc : Good Ω c) (hc' : Good Ω' c') (hU : U ⊆ Ω)
    (ho : IsOpen U) (hS : ContinuousOn S U) (hi : InjOn S U) (hm : MapsTo S (U ∩ c) c')
    (hd : DifferentiableOn ℂ S (U \ c)) {x : ℂ} (hx : x ∈ c ∩ U) (hxS : S x ∈ Ω') : DifferentiableAt ℂ S x := by
  obtain ⟨V, hV, hoV, hxV, hVS, e⟩ := patch (arcs_mono hc.arcs hU ho) hc'.arcs hS hi hm ho hx hxS
  have hoS : IsOpen (S '' V) := Lib.N11_4Tfr.isOpen_image hoV (hS.mono hV) (hi.mono hV)
  have hs : Setup V c S := by
    refine ⟨hoV, hS.mono hV, hi.mono hV, hd.mono (sdiff_subset_sdiff_left hV), arcs_mono hc.arcs (hV.trans hU) hoV,
      fun K hK => hc.h1 K (hK.trans (hV.trans hU)), measure_mono_null (inter_subset_inter_right _ (hV.trans hU)) hc.area, ?_, ?_⟩
    · rw [e]; exact h1_inter hc'.h1 hVS hoS
    · rw [e]; exact dim_inter hc'.dim hVS
  exact (h V c S hs).differentiableAt (hoV.mem_nhds hxV)

/-- The inverse of an injective continuous map of an open set is continuous. -/
theorem continuousOn_inv {U : Set ℂ} {S : ℂ → ℂ} (ho : IsOpen U) (hS : ContinuousOn S U) (hi : InjOn S U) :
    ContinuousOn (Function.invFunOn S U) (S '' U) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  intro N hN
  rw [hi.leftInvOn_invFunOn hy] at hN
  obtain ⟨M, hM, hMo, hyM⟩ := _root_.mem_nhds_iff.1 hN
  have h1 : IsOpen (S '' (U ∩ M)) := Lib.N11_4Tfr.isOpen_image (ho.inter hMo) (hS.mono inter_subset_left) (hi.mono inter_subset_left)
  refine Filter.mem_map.2 (mem_of_superset (h1.mem_nhds ⟨y, ⟨hy, hyM⟩, rfl⟩) ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_preimage, hi.leftInvOn_invFunOn hz.1]; exact hM hz.2

/-- **Real values are removable**: a homeomorphism which is holomorphic where its values are not real is holomorphic. -/
theorem real_values {U : Set ℂ} {S : ℂ → ℂ} (ho : IsOpen U) (hS : ContinuousOn S U) (hi : InjOn S U)
    (hd : ∀ y ∈ U, (S y).im ≠ 0 → DifferentiableAt ℂ S y) : DifferentiableOn ℂ S U := by
  set T := Function.invFunOn S U with hT
  have hTS : ∀ y ∈ U, T (S y) = y := fun y hy => hi.leftInvOn_invFunOn hy
  have hoV : IsOpen (S '' U) := Lib.N11_4Tfr.isOpen_image ho hS hi
  set G := U ∩ S ⁻¹' {z | z.im ≠ 0} with hG
  have hGo : IsOpen G := hS.isOpen_inter_preimage ho (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hGd : DifferentiableOn ℂ S G := fun y hy => (hd y hy.1 hy.2).differentiableWithinAt
  have hGi : InjOn S G := hi.mono inter_subset_left
  have hTd : DifferentiableOn ℂ T (S '' U \ {z | z.im = 0}) := by
    have e : S '' U \ {z | z.im = 0} = S '' G := by
      ext w; constructor
      · rintro ⟨⟨y, hy, rfl⟩, hw⟩; exact ⟨y, ⟨hy, hw⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    rw [e]
    refine (Lib.N79_1Ring.differentiableOn_invFunOn hGo hGd hGi).congr ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [hTS y hy.1, hGi.leftInvOn_invFunOn hy]
  have hTV : DifferentiableOn ℂ T (S '' U) := QuantumZipper.painleveRealLine T _ hoV (continuousOn_inv ho hS hi) hTd
  have hTi : InjOn T (S '' U) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hTS a ha, hTS b hb] at hab; rw [hab]
  have e : T '' (S '' U) = U := by
    ext y; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [hTS a ha]; exact ha
    · intro hy; exact ⟨S y, ⟨y, hy, rfl⟩, hTS y hy⟩
  have h := Lib.N79_1Ring.differentiableOn_invFunOn hoV hTV hTi
  rw [e] at h
  refine h.congr fun y hy => ?_
  have := hTi.leftInvOn_invFunOn (mem_image_of_mem S hy)
  rw [hTS y hy] at this
  exact this.symm

/-- **Theorem 1.2** from its steps. -/
theorem U1_of (h1 : CriticalFK.S45.U1_diam) (h2 : CriticalFK.S45.U1_count) (h3 : CriticalFK.S45.U1_mean)
    (h4 : CriticalFK.S45.U1_lines) : CriticalFK.S45.U1 := fun Ω c S h =>
  h4 Ω c S h.isOpen h.cont h.inj h.arcs.closed h.hol h.area fun K hK hc => h3 h1 h2 Ω c S h K hK hc

/-- Two good chords are a removable pair. -/
theorem U1_pair_of (h1 : CriticalFK.S45.U1) : CriticalFK.S45.U1_pair := by
  intro c c' _ _ _ hc' hg hg' U hU ho S hS hi hm hd
  refine real_values ho hS hi fun y hy him => ?_
  by_cases hyc : y ∈ c.finiteTrace
  · have h0 := im_nonneg hc' (hm ⟨hy, hyc⟩)
    exact diffAt h1 hg hg' hU ho hS hi hm hd ⟨hyc, hy⟩ (mem_H.2 (lt_of_le_of_ne h0 (Ne.symm him)))
  · exact hd.differentiableAt (((arcs_mono hg.arcs hU ho).closed).mem_nhds ⟨hy, hyc⟩)

end CriticalFK.P296
