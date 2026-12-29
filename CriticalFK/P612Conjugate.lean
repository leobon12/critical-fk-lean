import CriticalFK.P612RingFlip
import CriticalFK.P612Ring

/-! P612: conjugating a comparison by the full annular charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49

theorem annular_comparison {r s : ℝ} {U V T T' : Set ℂ} {p p' : ℂ} {a b f : ℂ → ℂ}
    (ha : P615.FullChart r U T p a) (hb : P615.FullChart s V T' p' b)
    (hbi : InjOn b (P615.cring s))
    (hd : DifferentiableOn ℂ f U) (hf : BijOn f U V)
    (hc : ContinuousOn f (U ∪ sphere 0 1))
    (he : MapsTo f (sphere 0 1) (sphere 0 1)) :
    r = s ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ring r, f (a z) = b (c * z) := by
  let g : ℂ → ℂ := fun z => Function.invFunOn b (P615.cring s) (f (a z))
  have bi : ∀ z ∈ P615.cring s, Function.invFunOn b (P615.cring s) (b z) = z :=
    fun z hz => hbi.leftInvOn_invFunOn hz
  have asub : ring r ⊆ P615.cring r := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have bsub : ring s ⊆ P615.cring s := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have alow : sphere (0 : ℂ) r ⊆ P615.cring r := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    exact ⟨hn.ge, hn.le.trans ha.radius.2.le⟩
  have blow : sphere (0 : ℂ) s ⊆ P615.cring s := by
    intro z hz
    have hn : ‖z‖ = s := by simpa using hz
    exact ⟨hn.ge, hn.le.trans hb.radius.2.le⟩
  have am : MapsTo a (ring r) U := ha.image ▸ mapsTo_image a (ring r)
  have g1 : ∀ z ∈ ring r, g z ∈ ring s ∧ b (g z) = f (a z) := by
    intro z hz
    have hfm := hf.mapsTo (am hz)
    rw [← hb.image] at hfm
    obtain ⟨v, hv, hev⟩ := hfm
    have hg : g z = v := by dsimp [g]; rw [← hev, bi v (bsub hv)]
    exact ⟨hg ▸ hv, by rw [hg, hev]⟩
  have g2 : ∀ z ∈ sphere (0 : ℂ) r, g z ∈ sphere (0 : ℂ) s ∧ b (g z) = f (a z) := by
    intro z hz
    obtain ⟨v, hv, hev⟩ := hb.low.surjOn (he (ha.low.mapsTo hz))
    have hg : g z = v := by dsimp [g]; rw [← hev, bi v (blow hv)]
    exact ⟨hg ▸ hv, by rw [hg, hev]⟩
  have gc : ContinuousOn g (ring r ∪ sphere 0 r) := by
    apply (P30.continuousOn_inv_compact (P615.isCompact_cring s) hb.full hbi).comp
    · apply hc.comp (ha.full.mono (union_subset asub alow))
      rintro z (hz | hz)
      · exact Or.inl (am hz)
      · exact Or.inr (ha.low.mapsTo hz)
    · rintro z (hz | hz)
      · exact ⟨g z, bsub (g1 z hz).1, (g1 z hz).2⟩
      · exact ⟨g z, blow (g2 z hz).1, (g2 z hz).2⟩
  have gd : DifferentiableOn ℂ g (ring r) := by
    apply (P613.inverse_hol (P615.isOpen_ring s) bsub hb.hol hbi).comp
      (hd.comp ha.hol am)
    intro z hz
    rw [hb.image]
    exact hf.mapsTo (am hz)
  have gb : BijOn g (ring r) (ring s) := by
    refine ⟨fun z hz => (g1 z hz).1, ?_, ?_⟩
    · intro z hz v hv hgv
      apply ha.inj (Or.inl hz) (Or.inl hv)
      apply hf.injOn (am hz) (am hv)
      rw [← (g1 z hz).2, ← (g1 v hv).2, hgv]
    · intro v hv
      have hvb : b v ∈ V := hb.image ▸ mem_image_of_mem b hv
      obtain ⟨u, hu, heu⟩ := hf.surjOn hvb
      rw [← ha.image] at hu
      obtain ⟨z, hz, rfl⟩ := hu
      refine ⟨z, hz, ?_⟩
      apply hbi (bsub (g1 z hz).1) (bsub hv)
      exact (g1 z hz).2.trans heu
  obtain ⟨hrs, c, hcn, hcg⟩ := ring_rotation_of_inner ha.pos ha.radius.2 hb.pos hb.radius.2
    gd gb gc (fun z hz => (g2 z hz).1)
  exact ⟨hrs, c, hcn, fun z hz => ((g1 z hz).2).symm.trans (congrArg b (hcg hz))⟩

theorem normalized_annular_comparison {r s : ℝ} {U V T T' : Set ℂ} {p p' : ℂ} {a b f : ℂ → ℂ}
    (ha : P615.FullChart r U T p a) (hb : P615.FullChart s V T' p' b)
    (hbi : InjOn b (P615.cring s))
    (hd : DifferentiableOn ℂ f U) (hf : BijOn f U V)
    (hc : ContinuousOn f (U ∪ sphere 0 1))
    (he : MapsTo f (sphere 0 1) (sphere 0 1))
    (hp : Tendsto (fun z => f (a z)) (𝓝[ring r] 1) (𝓝 p')) :
    r = s ∧ EqOn (fun z => f (a z)) b (ring r ∪ sphere 0 r) := by
  obtain ⟨hrs, c, hcn, hcg⟩ := annular_comparison ha hb hbi hd hf hc he
  haveI : (𝓝[ring r] (1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (circle_mem_closure_ring ha.radius.2 (by simp [S04.boundaryCircle]))
  have hct : Tendsto (fun z : ℂ => c * z) (𝓝[ring r] 1) (𝓝 (c * 1)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcm : MapsTo (fun z : ℂ => c * z) (ring r) (ring s ∪ S04.boundaryCircle) := by
    intro z hz
    apply Or.inl
    change s < ‖c*z‖ ∧ ‖c*z‖ < 1
    simpa only [norm_mul, hcn, one_mul, ← hrs] using (show r < ‖z‖ ∧ ‖z‖ < 1 from hz)
  have hbc : Tendsto (fun z : ℂ => b (c*z)) (𝓝[ring r] 1) (𝓝 (b c)) := by
    apply (hb.cont c (Or.inr hcn)).tendsto.comp
    apply tendsto_nhdsWithin_iff.2
    refine ⟨by simpa using hct, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using hcm hz
  have heq : b c = p' := tendsto_nhds_unique hbc
    (hp.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using hcg z hz))
  have hc1 : c = 1 := hb.inj (Or.inr hcn) (Or.inr (by simp [S04.boundaryCircle]))
    (heq.trans hb.root.symm)
  have hfg : EqOn (fun z => f (a z)) b (ring r) := by
    intro z hz
    simpa [hc1] using hcg z hz
  refine ⟨hrs, hfg.of_subset_closure ?_ ?_ subset_union_left ?_⟩
  · apply hc.comp (ha.full.mono ?_)
    · rintro z (hz | hz)
      · exact Or.inl (ha.image ▸ mem_image_of_mem a hz)
      · exact Or.inr (ha.low.mapsTo hz)
    · rintro z (hz | hz)
      · exact ⟨hz.1.le, hz.2.le⟩
      · have hn : ‖z‖ = r := by simpa using hz
        exact ⟨hn.ge, hn.le.trans ha.radius.2.le⟩
  · apply hb.full.mono
    rintro z (hz | hz)
    · exact ⟨hrs ▸ hz.1.le, hz.2.le⟩
    · have hn : ‖z‖ = s := by simpa [hrs] using hz
      exact ⟨hn.ge, hn.le.trans hb.radius.2.le⟩
  · rintro z (hz | hz)
    · exact subset_closure hz
    · exact inner_edge_closure ha.pos ha.radius.2 (by simpa using hz)

end CriticalFK.P612
