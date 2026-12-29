import CriticalFK.P611Split

/-! P611, part 6: a hole whose edge is a loop. Loops which are disjoint do not cross it, and this passes from a piece to the cut surface. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 hiding Lists agree arc_all arc_chord arc_ray bank_part bank_total bank_wall chord_cover chord_gap contact_lt contact_null contact_one contact_order contact_sum contact_transfer exists_lists exists_pocket glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero good match_lists piece_order piece_overlap piece_pocket pocket_piece ray_atom ray_cover ray_len ray_part_pos rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero same_times sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero side_unique sum_eq total_eq
open CriticalFK.S41 (Weldable2 bank PairRem OutsideMatch closedH IsCut inSurface lenM)
open scoped ENNReal Classical
open CriticalFK.S49 (flat LoopsBy SplitLoops Clear)
open CriticalFK.ST3 (LoopCollection Occurrence occurrenceLoop)

namespace CriticalFK.P611
open CriticalFK.P439

variable {x : Weld}

/-- The image of the closed hole is the closed hole of the image. -/
theorem hole_surface (hx : Weldable2 x) {p : Piece} {s : Side} (hp : PieceOf x s p) (K : Set ℂ) : hole (inSurface p K) = p.F '' hole K := by
  obtain ⟨_, _, c⟩ := S12E2.piece_chart hp
  have hc : IsClosed (p.F '' hole K) := ((isClosed_closure (s := pt '' (K ∩ closedH))).isCompact.image_of_continuousOn (c.1.2.mono (hole_sub K))).isClosed
  have hhalf : p.F '' closure half ⊆ closure half := by
    rw [S12E2.chart_closure c]; exact closure_mono fun z hz => (S12E2.piece_sub hp hz).1
  rw [surface_eq hp]
  refine Subset.antisymm (closure_minimal ?_ hc) ?_
  · rintro _ ⟨z, hz, rfl⟩; exact hz.1
  · refine (show p.F '' closure _ ⊆ _ from (c.1.2.mono (hole_sub K)).image_closure).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : pt u ∈ hole K := subset_closure (mem_image_of_mem pt hu)
    have h2 := piece_fin hx hp (hole_sub K h1) (OnePoint.coe_ne_infty u)
    have h3 : pt (value (p.F (pt u))) ∈ p.F '' hole K := by rw [pt_value h2]; exact mem_image_of_mem _ h1
    exact ⟨value (p.F (pt u)), ⟨h3, pt_closed.1 (hhalf (image_mono (hole_sub K) h3))⟩, pt_value h2⟩

/-- **A hole which no loop crosses**: its points on the boundary of the half-plane lie on a loop which is contained in it. -/
structure Tidy (Γ : LoopCollection) (K : Set ℂ) : Prop where
  half : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ closure half
  sides : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ hole K ∨ Disjoint (occurrenceLoop i).trace (hole K)
  edge : hole K ⊆ IGBlueprint.half ∨ ∃ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ hole K ∧
    ∀ z ∈ hole K, z ∉ IGBlueprint.half → z ∈ (occurrenceLoop i).trace

theorem Tidy.clear {Γ : LoopCollection} {K : Set ℂ} (h : Tidy Γ K) (hK : IsClosed K) : Clear Γ K := fun i => by
  rcases h.sides i with h1 | h1
  · exact Or.inr fun z hz => ((mem_hole hK).1 (h1 hz)).1
  · have h2 : ∀ z ∈ flat (occurrenceLoop i).trace, z ∈ closedH := fun z hz => pt_closed.1 (h.half i hz)
    exact Or.inl fun z hz => ⟨h2 z hz, fun h' => disjoint_left.1 h1 hz ((mem_hole hK).2 ⟨h', h2 z hz⟩)⟩

/-- **From a piece to the surface.** -/
theorem Tidy.step {Γ : LoopCollection} {d : Side → CutData} {Δ : Side → ℕ → LoopCollection} (hx : Weldable2 x) (hd : S41.IsCut 2 x.raw d)
    (hS : SplitLoops Γ d Δ) (hΓ : Γ.IsSimpleDisjoint) {s : Side} {m : ℕ} (h₀ : ((d s).out m).isSome) {K : Set ℂ} (h : Tidy (Δ s m) K) :
    Tidy Γ (inSurface ((d s).piece m) K) := by
  have p₀ := piece_of hd h₀
  obtain ⟨b, hb⟩ := hS.1 s m h₀
  have hinj := piece_inj hx p₀
  obtain ⟨_, _, c⟩ := S12E2.piece_chart p₀
  have hU : ∀ w ∈ IGBlueprint.half, ((d s).piece m).F w ∈ ((d s).piece m).U := fun w hw => c.1.1.2.2.1.mapsTo hw
  -- a loop in another piece
  have other : ∀ i : Occurrence Γ, (∀ δ, (b δ).1 ≠ i) → Disjoint (occurrenceLoop i).trace (((d s).piece m).F '' hole K) := fun i hi => by
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨w, hw, rfl⟩ := hz'
    by_cases hh : w ∈ IGBlueprint.half
    · obtain ⟨⟨t, j⟩, ⟨h1, h2⟩, h3⟩ := hS.2 i
      have hq := piece_of hd h1
      obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 (h2 hz) _ c.1.1.2.1.1 (hU w hh)
      have e : ((d s).piece m).U = ((d t).piece j).U := S12E2.comp_eq (S12E2.piece_comp p₀) (S12E2.piece_comp hq) hu hu'
      have h4 : (s, m) = (t, j) := h3 (s, m) ⟨h₀, by show _ ⊆ closure ((d s).piece m).U; rw [e]; exact h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      exact hi (b.symm ⟨i, h2⟩) (by rw [b.apply_symm_apply])
    · rcases h.edge with h1 | ⟨δ, h1, h2⟩
      · exact hh (h1 hw)
      · refine disjoint_left.1 (hΓ.2 _ _ (hi δ)) ?_ hz
        rw [(hb δ).2.2]; exact mem_image_of_mem _ (h2 w hw hh)
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · obtain ⟨⟨t, j⟩, ⟨h1, h2⟩, -⟩ := hS.2 i
    exact h2.trans (closure_mono fun z hz => (S12E2.piece_sub (piece_of hd h1) hz).1)
  · rw [hole_surface hx p₀]
    by_cases hi : ∃ δ, (b δ).1 = i
    · obtain ⟨δ, rfl⟩ := hi
      rw [(hb δ).2.2]
      rcases h.sides δ with h1 | h1
      · exact Or.inl (image_mono h1)
      · refine Or.inr (disjoint_left.2 ?_)
        rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, e⟩
        exact disjoint_left.1 h1 hu (hinj (hole_sub K hw) (h.half δ hu) e ▸ hw)
    · push Not at hi; exact Or.inr (other i hi)
  · rw [hole_surface hx p₀]
    rcases h.edge with h1 | ⟨δ, h1, h2⟩
    · refine Or.inl ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (S12E2.piece_sub p₀ (hU w (h1 hw))).1
    · refine Or.inr ⟨(b δ).1, by rw [(hb δ).2.2]; exact image_mono h1, ?_⟩
      rintro _ ⟨w, hw, rfl⟩ hn
      rw [(hb δ).2.2]
      exact mem_image_of_mem _ (h2 w hw fun hh => hn (S12E2.piece_sub p₀ (hU w hh)).1)

/-- The hole is the whole half-plane, and its boundary is a loop. -/
theorem tidy_whole {Γ : LoopCollection} (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ closure half)
    (he : ∃ i : Occurrence Γ, (occurrenceLoop i).trace = frontier half) : Tidy Γ closedH := by
  have e : hole closedH = closure half := by
    refine Subset.antisymm (hole_sub _) (closure_mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨le_of_lt (show 0 < z.im from hz), le_of_lt (show 0 < z.im from hz)⟩, rfl⟩
  refine ⟨hh, fun i => Or.inl (e ▸ hh i), Or.inr ?_⟩
  obtain ⟨i, hi⟩ := he
  refine ⟨i, e ▸ hh i, fun z hz hn => ?_⟩
  rw [hi, Lib.N7_4.frontier_half_eq]; exact ⟨e ▸ hz, hn⟩

/-- A compact hole inside. -/
theorem tidy_inside {Γ : LoopCollection} (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ closure half)
    (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) (hC : Clear Γ K) : Tidy Γ K := by
  have e : hole K = pt '' K := by
    have h1 : K ∩ closedH = K := inter_eq_left.2 fun z hz => le_of_lt (show 0 < z.im from hKH hz)
    rw [hole, h1]; exact (hK.image OnePoint.continuous_coe).isClosed.closure_eq
  have h2 : flat (pt '' K) = K := preimage_image_eq _ OnePoint.coe_injective
  refine ⟨hh, fun i => ?_, Or.inl ?_⟩
  · rw [e]
    rcases hC i with h | h
    · refine Or.inr (disjoint_left.2 ?_)
      rintro _ hz ⟨z, hz', rfl⟩
      exact (h hz).2 hz'
    · exact Or.inl (in_closed (hs i) (hK.image OnePoint.continuous_coe).isClosed (by rw [h2]; exact h))
  · rw [e]; rintro _ ⟨z, hz, rfl⟩; exact S13C0.pt_mem.2 (hKH hz)

end CriticalFK.P611
