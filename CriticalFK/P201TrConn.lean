import CriticalFK.P201Tr

/-! P201: the closed set of a transferred layer is connected with the complement of the window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical

namespace CriticalFK.P201

section
variable {V W V0 W0 : Window} {f g : ℂ → ℂ} (H : Ch V W V0 W0 f g) {A : Layer}
include H

/-- A part of the transferred set which does not meet the complement of the window is empty. -/
theorem tr_side (hE : ∀ s ∈ W, s ∉ W0 → Tendsto g (𝓝[(W0 : Set ℂ)] s) (Bornology.cobounded ℂ))
    (hb : Bornology.IsBounded (tr V W V0 W0 f g A).trace)
    (hA : IsConnected (A.trace ∪ (points V)ᶜ)) (hV : (points V)ᶜ.Nonempty) {u v : Set ℂ}
    (hu : IsClosed u) (hv : IsClosed v)
    (hS : (tr V W V0 W0 f g A).trace ∪ (points W)ᶜ ⊆ u ∪ v) (hd : Disjoint u v)
    (hW : (points W)ᶜ ⊆ u) : (tr V W V0 W0 f g A).trace ∪ (points W)ᶜ ⊆ u := by
  set T := (tr V W V0 W0 f g A).trace with hT
  have hTc : IsClosed T := (tr V W V0 W0 f g A).closed.isClosed
  have hK : IsCompact (T ∩ v) := (Metric.isCompact_of_isClosed_isBounded hTc hb).inter_right hv
  have hvW : ∀ s ∈ v, s ∈ W := fun s hs => by
    by_contra h; exact disjoint_left.1 hd (hW h) hs
  have hmT : ∀ z ∈ A.trace, z ∈ V0 → f z ∈ T := fun z h1 h2 => Or.inl (subset_closure ⟨z, ⟨h1, h2⟩, rfl⟩)
  have hAc : IsClosed (A.trace ∪ (points V)ᶜ) := A.closed.isClosed.union V.isOpen.isClosed_compl
  set A2 : Set ℂ := {z | z ∈ A.trace ∧ z ∈ V0 ∧ f z ∈ v} with hA2
  have c2 : IsClosed A2 := by
    rw [isClosed_iff_ultrafilter]
    intro x l hl hx
    have h1 : (T ∩ v) ∈ l.map f := by
      rw [Ultrafilter.mem_map]
      filter_upwards [hx] with z hz using ⟨hmT z hz.1 hz.2.1, hz.2.2⟩
    obtain ⟨s, hs, hls⟩ := hK.ultrafilter_le_nhds (l.map f) (le_principal_iff.2 h1)
    have h2 : Tendsto f l (𝓝 s) := hls
    have h3 : ∀ᶠ z in (l : Filter ℂ), g (f z) = z := by
      filter_upwards [hx] with z hz using H.gf z hz.2.1
    have h4 : ∀ᶠ z in (l : Filter ℂ), f z ∈ (W0 : Set ℂ) := by
      filter_upwards [hx] with z hz using H.hf.2.mapsTo hz.2.1
    by_cases h0 : s ∈ W0
    · have h5 : Tendsto g (𝓝 s) (𝓝 (g s)) :=
        (H.hg.1.continuousOn.continuousAt (W0.isOpen.mem_nhds h0)).tendsto
      have h6 : Tendsto (fun z => z) (l : Filter ℂ) (𝓝 (g s)) := (h5.comp h2).congr' h3
      have h7 : x = g s := tendsto_nhds_unique hl h6
      rw [h7]
      refine ⟨?_, H.hg.2.mapsTo h0, ?_⟩
      · rw [← h7]
        exact isClosed_iff_ultrafilter.1 A.closed.isClosed x l hl (mem_of_superset hx fun z hz => hz.1)
      · show f (g s) ∈ v
        rw [H.fg s h0]; exact hs.2
    · have h5 := (hE s (hvW s hs.2) h0).comp (tendsto_nhdsWithin_iff.2 ⟨h2, h4⟩)
      have h6 : Tendsto (fun z => z) (l : Filter ℂ) (Bornology.cobounded ℂ) := h5.congr' h3
      exact absurd (tendsto_id.mono_left hl : Tendsto (fun z => z) (l : Filter ℂ) (𝓝 x))
        (h6.not_tendsto (Metric.disjoint_cobounded_nhds x))
  set R : Set ℂ := (A.trace ∪ (points V)ᶜ) \ A2 with hR
  have cR : IsClosed R := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases h : x ∈ A2
    · have h1 : (V0 : Set ℂ) ∩ f ⁻¹' uᶜ ∈ 𝓝 x :=
        (H.hf.1.continuousOn.isOpen_inter_preimage V0.isOpen hu.isOpen_compl).mem_nhds
          ⟨h.2.1, fun h' => disjoint_left.1 hd h' h.2.2⟩
      filter_upwards [h1] with z hz hzR
      rcases hzR.1 with h2 | h2
      · exact hzR.2 ⟨h2, hz.1, (hS (Or.inl (hmT z h2 hz.1))).resolve_left hz.2⟩
      · exact h2 (H.hV hz.1)
    · have h1 : x ∉ A.trace ∪ (points V)ᶜ := fun h' => hx ⟨h', h⟩
      filter_upwards [hAc.isOpen_compl.mem_nhds h1] with z hz hzR using hz hzR.1
  have h0 : ∀ z ∈ A.trace, z ∈ V0 → f z ∈ u := by
    have hdis : Disjoint R A2 := disjoint_sdiff_left
    have hcov : A.trace ∪ (points V)ᶜ ⊆ R ∪ A2 := fun z hz => by
      by_cases h : z ∈ A2
      · exact Or.inr h
      · exact Or.inl ⟨hz, h⟩
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hAc).1 hA.isPreconnected _ _ cR c2 hcov hdis with h | h
    · intro z h1 h2
      refine (hS (Or.inl (hmT z h1 h2))).resolve_right fun h3 => (h (Or.inl h1)).2 ⟨h1, h2, h3⟩
    · obtain ⟨z, hz⟩ := hV
      exact absurd (H.hV (h (Or.inr hz)).2.1) hz
  refine union_subset (union_subset (closure_minimal ?_ hu) ?_) hW
  · rintro _ ⟨z, hz, rfl⟩
    exact h0 z hz.1 hz.2
  · intro z hz
    exact hW fun h => not_front h hz

/-- **Connectedness.** -/
theorem tr_conn (hE : ∀ s ∈ W, s ∉ W0 → Tendsto g (𝓝[(W0 : Set ℂ)] s) (Bornology.cobounded ℂ))
    (hb : Bornology.IsBounded (tr V W V0 W0 f g A).trace)
    (hA : IsConnected (A.trace ∪ (points V)ᶜ)) (hV : (points V)ᶜ.Nonempty)
    (hWc : IsConnected (points W)ᶜ) :
    IsConnected ((tr V W V0 W0 f g A).trace ∪ (points W)ᶜ) := by
  refine ⟨hWc.nonempty.inr, ?_⟩
  have hc : IsClosed ((tr V W V0 W0 f g A).trace ∪ (points W)ᶜ) :=
    (tr V W V0 W0 f g A).closed.isClosed.union W.isOpen.isClosed_compl
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hc]
  intro u v hu hv hS hd
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed W.isOpen.isClosed_compl).1 hWc.isPreconnected
    u v hu hv (subset_union_right.trans hS) hd with h | h
  · exact Or.inl (tr_side H hE hb hA hV hu hv hS hd h)
  · exact Or.inr (tr_side H hE hb hA hV hv hu (union_comm u v ▸ hS) hd.symm h)

end

end CriticalFK.P201
