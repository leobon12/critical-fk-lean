import CriticalFK.P2009Key
import CriticalFK.P1491Plan

/-! P2009: `P1491.GapCompare`: the separation of the pieces of the inner exploration goes over from the chart of the partner to the first chart. -/
noncomputable section
open Set Filter Topology Metric
open scoped Real
namespace CriticalFK.P2009
open ST1 I01 S03 P490 P579 P1491

/-- Pieces which are apart in the second chart are apart in the first chart. -/
theorem transfer {red : Bool} {e : PassageCase} {r P : ℝ} {y y' : TargetedSample} {J : JoinedDisk y.main.1 y.main.2} {J' : JoinedDisk y'.main.1 y'.main.2}
    {tw : Bool} {Φ : FlagSphere (representative J'.sample.1).1.val → FlagSphere (representative J.sample.1).1.val}
    {h : FlagSphere (representative J.sample.1).1.val → Sphere} {h' : FlagSphere (representative J'.sample.1).1.val → Sphere}
    (C : Core red e r P y y' J J' tw Φ) (hJ' : Coloured.ExactAt red J') {c δ : ℝ}
    (hd : ∀ x ∈ (Coloured.interiorAt red J').cell, ∀ x' ∈ (Coloured.interiorAt red J').cell, c ≤ dist (h' x) (h' x') → δ ≤ dist (h (Φ x)) (h (Φ x')))
    (hS : StartSep e r P (drawnMain red y' J') (coreSlot e r y) h' c) : HelperSep red e r P y J h δ := by
  obtain ⟨-, h0, -⟩ := targeted_good (tr := y'.trace) (P1742.geo hJ') (F := y'.main) rfl rfl
  change (drawnMain red y' J').state 0 = _ at h0
  have hcK : IsCompact (Coloured.interiorAt red J').cell := (P1486.cell_closed red J').isCompact
  have hA : ∀ S, (Coloured.interiorAt red J').arc (coreSlot e r y) S ⊆ (Coloured.interiorAt red J').cell := fun S =>
    iUnion₂_subset fun i _ => P1487.slotTrace_cell _ i
  have harc : ∀ k, nearArc red e r P y J k = Φ '' startArc e P (drawnMain red y' J') (coreSlot e r y) k := fun k => by
    unfold startArc; rw [h0, C.arc]; rfl
  have hbey : ∀ k, P1491.beyond red e r P y J k = Φ '' startBeyond e P (drawnMain red y' J') (coreSlot e r y) k := fun k => by
    unfold startBeyond; rw [h0, C.arc]; rfl
  have hcl : ∀ X N, closure X ⊆ N → N ⊆ (Coloured.interiorAt red J').cell → closure (Φ '' X) ⊆ Φ '' N := fun X N h1 h2 => by
    have h3 : IsCompact (Φ '' closure X) := (isClosed_closure.isCompact).image_of_continuousOn (C.cont.mono (h1.trans h2))
    exact (closure_minimal (image_mono subset_closure) h3.isClosed).trans (image_mono h1)
  obtain ⟨s1, N, F, n1, n2, n3, n4, f1, f2, f3, f4, d1, d2, d3⟩ := hS
  have sarc : ∀ k, startArc e P (drawnMain red y' J') (coreSlot e r y) k ⊆ (Coloured.interiorAt red J').cell := fun k => by
    unfold startArc; rw [h0]; exact hA _
  have sbey : ∀ k, startBeyond e P (drawnMain red y' J') (coreSlot e r y) k ⊆ (Coloured.interiorAt red J').cell := fun k => by
    unfold startBeyond; rw [h0]; exact hA _
  rw [h0] at n4 f3 f4
  refine ⟨C.sub, by rw [harc]; exact s1.image Φ, Φ '' N, Φ '' F, n1.image Φ (C.cont.mono n4), ?_, ?_, ?_, f1.image Φ (C.cont.mono f3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← C.near]; exact hcl _ _ n2 n4
  · rw [harc]; exact image_mono n3
  · rw [← C.cell]; exact image_mono n4
  · rw [← C.far]; exact hcl _ _ f2 f3
  · rw [← C.cell]; exact image_mono f3
  · obtain ⟨p, p1, p2⟩ := f4
    exact ⟨Φ p, mem_image_of_mem Φ p1, by rw [← C.arc]; exact mem_image_of_mem Φ p2⟩
  · rw [harc]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact hd x (sarc _ hx) x' (f3 hx') (d1 x hx x' hx')
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact hd x (n4 hx) x' (f3 hx') (d2 x hx x' hx')
  · rw [hbey]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact hd x (n4 hx) x' (sbey _ hx') (d3 x hx x' hx')

/-- **The comparison of the two charts.** -/
theorem GapCompare_of : CriticalFK.P1491.GapCompare := by
  intro _ red d e _ hh c hc κ hκ ρ _ w w' J h J' h' ψ γ hT hC hJ hX hJ' hX' hD hF hW hL hS
  obtain ⟨ρ₀, k1, -, hlev⟩ := chart_level (ε := κ/4) (by positivity)
  obtain ⟨ε, hε, hap⟩ := hF.apart (κ := 1/8) (by norm_num)
  obtain ⟨ρ₁, hρ₁, hfar⟩ := far_coord hε
  set s := min (ρ₀/2) ρ₁ with hs
  have hs0 : 0 < s := lt_min (by positivity) hρ₁
  have hs1 : s < ρ₀ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨ε₂, hε₂, hnear⟩ := near_coord (η := s^2) (by positivity)
  obtain ⟨δ, hδ, hlink⟩ := hD.linked ε₂ hε₂
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hap, hlink, hF.size.eventually_ge_atTop 16] with n h1 h2 h3
  have eJ := P1491.joinedAt_exact (hJ n)
  have eJ' := P1491.joinedAt_exact (hJ' n)
  obtain ⟨tw, Φ, C⟩ := core_exists (hT n) hh (hC n) (hJ n) (hJ' n)
  refine transfer C eJ' (h' := h' n) (c := c) (fun x hx x' hx' hxx => ?_) (hS n)
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨S₀, g1, g2, g3, g4, g5⟩ := h2 (Φ x) (C.cell ▸ mem_image_of_mem Φ hx) (Φ x') (C.cell ▸ mem_image_of_mem Φ hx') hcon
  have T := two_charts C eJ eJ' (hX n) (hX' n)
  exact absurd hxx (not_le.2 (far_apart C eJ eJ' (hX n) (hX' n) hκ (hW n) (hL n) (by exact_mod_cast h3) hs0
    (fun b ζ => hlev s hs0 hs1 T b ζ) h1
    (fun b ζ hζ x hx x' hx' i1 i2 => hfar b ζ hζ x hx x' hx' (i1.trans (min_le_right _ _)) (i2.trans (min_le_right _ _)))
    hnear hx hx' g1 g2 g3 g4 g5))

end CriticalFK.P2009
#print axioms CriticalFK.P2009.GapCompare_of
