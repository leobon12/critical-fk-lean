import CriticalFK.P2270Read
import CriticalFK.P2262Law
import CriticalFK.P2205Plan

/-! P2270: **the paired slot** (`Gap3_of`): the slot which a jump consumes at a positive position is the partner of a bridge, it lies strictly inside of the interface which created it, and it stands at the place of the piece.
`one_spot` is the statement for one sample. No estimate of the mesh is needed: active and paired slot are the two sides of the SAME edge, so the cell of the bridge is the edge of the label. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2270
open I01 P701 P799 P965 P1622 P1624 P1998 P2025 P2205 P1647

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {s : Ω × MosaicMarks}

/-- The place of the edges with the labels v lies in every window around the limit of the positions of v. -/
theorem edges_rim (hP : Tendsto x.primary.scale atTop atTop) {p : BoundaryPort} {v d : ℕ → ℕ} (hv : ∀ᶠ j in atTop, (v j, d j) ∈ face x c s p j) {ω α β : ℝ}
    (hd : Tendsto (fun j => (d j : ℝ) / x.primary.scale j) atTop (𝓝 ω)) (h1 : α < ω) (h2 : ω < β) {A : ℕ → Set ST1.Sphere} (hA : ∀ᶠ j in atTop, A j = gaugePlacement .marks x s.1 j '' edges x s.1 j (v j)) :
    spatialUpperLimit A ⊆ rim x c s p α β := by
  refine subset_iInter fun n => P1312.upper_mono ?_
  filter_upwards [hA, hv, hd.eventually (lt_mem_nhds h1), hd.eventually (gt_mem_nhds h2), hP.eventually_gt_atTop 0] with j k1 k2 k3 k4 k5
  rw [k1]
  refine image_mono (subset_biUnion_of_mem (u := fun a : ℕ × ℕ => edges x s.1 j a.1) (x := (v j, d j)) ⟨k2, ?_, ?_⟩)
  · refine le_trans ?_ ((lt_div_iff₀ k5).1 k3).le
    exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]) k5.le
  · refine ((div_lt_iff₀ k5).1 k4).le.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / (n + 1) by positivity]) k5.le

/-- **The cell of a bridge is the edge of its paired slot.** -/
theorem cell_edge (E : P2263.Sure x.primary s.1 c.key.requests s.2) {b : Fin c.blocks} {n l : ℕ} (hn : (c.groups.getD b.val [])[n]? = some l) {a : S12.Address} {κ : ℚ}
    (hi : (mosaicRequests c.key.requests)[l]? = some (.bridge a κ)) {σ : F14.Side} {v : ℕ → ℕ} (V : Pair x.primary s.1 c.key.requests s.2 a l σ v) :
    ∀ᶠ j in atTop, ((blockPiece c b (x.primary.finite j s.1) (x.primary.scale j) s.2 n).map (·.cell)).getD ∅ = edges x s.1 j (v j) ∧ (edges x s.1 j (v j)).Nonempty := by
  filter_upwards [V, jump_facts E.gen.env hi rfl rfl] with j ⟨c1, z, e, q, h1, h2, h3, h4, h5, h6, h7⟩ ⟨_, z', e', _, _, _, k1, k2, _, _⟩
  cases h3.1.symm.trans k1.1
  obtain ⟨z', q1, q2, q3, -⟩ := P872.step_data h1 h3.2
  cases h3.1.symm.trans q1
  have key := same_edge q2 q3 h4 h7
  have cell : ((blockPiece c b (x.primary.finite j s.1) (x.primary.scale j) s.2 n).map (·.cell)).getD ∅ = activeEdgeTrace z := by
    have : blockPiece c b (x.primary.finite j s.1) (x.primary.scale j) s.2 n = some (pc x.primary s.1 c.key.requests s.2 l (.bridge a κ) j) := by
      unfold blockPiece
      rw [hn]
      exact K16.pieces_get hi
    rw [this]
    have hr : (pc x.primary s.1 c.key.requests s.2 l (.bridge a κ) j).request = .bridge a κ := by
      simp only [pc, readMosaicPiece]; split <;> rfl
    simp only [Option.map_some, Option.getD_some]
    unfold MosaicPiece.cell
    rw [hr]
    simp only [k2, Option.map_some, Option.getD_some]
  have ne := P1376.active_nonempty (P1647.valid_state h1 h2 h3.1)
  rw [key] at ne
  exact ⟨cell.trans key, ne⟩

/-- **The statement for one sample.** -/
theorem one_spot (hP : Tendsto x.primary.scale atTop atTop) (E : P2263.Sure x.primary s.1 c.key.requests s.2) (Z : P1644.Set3 x.primary s.1 s.2) (hC : P2262.Clean (x.primary.limit s.1))
    (N : P2261.New x.primary s.1 c.key.requests s.2) {b : Fin c.blocks} {n i u l v : ℕ} {rev : Bool} {k : ℕ} {ω : ℝ} (hn : (c.groups.getD b.val [])[n]? = some l) (hl : HasKind c IsJump l)
    (hi : HasKind c IsSweep i ∨ HasKind c IsRing i) (hL : LastAt x c s (i,true,u) (l,false,v) rev k ω) (hω : 0 < ω) :
    Inner x c s (i,true,u) ω ω ∧ (wholePiece x c b s n).Nonempty ∧ ∀ α β, α < ω → ω < β → wholePiece x c b s n ⊆ rim x c s (i,true,u) α β := by
  obtain ⟨r, hr, hj⟩ := hl
  obtain ⟨r0, h0, hr0⟩ : ∃ r0, (mosaicRequests c.key.requests)[i]? = some r0 ∧ (r0.isSweep = true ∨ r0.isChunk = true) := by
    rcases hi with ⟨r0, h, h'⟩ | ⟨r0, h, h'⟩
    · exact ⟨r0, h, .inl h'⟩
    · exact ⟨r0, h, .inr h'⟩
  have hd : ∀ᶠ j in atTop, 0 < last x c s (i,true,u) (l,false,v) rev k j := by
    filter_upwards [hL.eventually (lt_mem_nhds hω), hP.eventually_gt_atTop 0] with j h1 h2
    have := (div_pos_iff_of_pos_right h2).1 h1
    exact_mod_cast this
  -- the label at the last position
  have lab : ∀ j, ∃ w, 0 < last x c s (i,true,u) (l,false,v) rev k j → (w, last x c s (i,true,u) (l,false,v) rev k j) ∈ face x c s (i,true,u) j ∧ ∃ b, (w, b) ∈ face x c s (l,false,v) j := by
    intro j
    by_cases h : 0 < last x c s (i,true,u) (l,false,v) rev k j
    swap
    · exact ⟨0, fun h' => (h h').elim⟩
    obtain ⟨⟨w, d⟩, h1, h2⟩ := List.mem_map.1 (foldr_mem h)
    obtain ⟨h3, h4⟩ := List.mem_filter.1 h1
    obtain ⟨⟨w', d'⟩, h5, h6, -⟩ := of_decide_eq_true h4
    dsimp only at h6 h2
    subst h6
    refine ⟨w', fun _ => ⟨?_, _, h5⟩⟩
    have h7 : d = last x c s (i,true,u) (l,false,v) rev k j := h2
    rw [← h7]; exact h3
  choose w hw using lab
  have hv := hd.mono fun j h => (hw j h).1
  have hq := hd.mono fun j h => (hw j h).2
  have hu : u < 2 := by
    by_contra hu
    obtain ⟨j, h⟩ := hv.exists
    unfold face at h
    rw [ports_two _ _ _ _ _ (by omega)] at h; cases h
  obtain ⟨⟨a, κ, rfl⟩, σ, V⟩ := read E Z N hr hj h0 hr0 hu hv hd hq
  have D := partner_deep E Z hC hr hj h0 hr0 hu V (d := fun j => (last x c s (i,true,u) (l,false,v) rev k j : ℤ)) (hv.mono fun j h => ⟨_, rfl, h⟩)
  have C := cell_edge E hn hr V
  refine ⟨deep_inner hP hω ?_ D, ?_, fun α β h1 h2 => edges_rim hP hv hL h1 h2 (C.mono fun j h => by rw [h.1])⟩
  · simp only [Int.cast_natCast]; exact hL
  · have := P1312.upper_meets (A := fun j => gaugePlacement .marks x s.1 j '' ((blockPiece c b (x.primary.finite j s.1) (x.primary.scale j) s.2 n).map (·.cell)).getD ∅) isCompact_univ
      (C.mono fun j h => by rw [h.1, inter_univ]; exact h.2.image _)
    rw [inter_univ] at this; exact this
end

/-- **`P2205.Gap3`: the paired slot.** -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2205.Gap3 := by
  intro κ Ω _ x T F L hb c hc hR
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae hT hF hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨he, hm⟩ := P1469.extraction_of hp
  have K := P2205.kinds_ae hT hF κ Ω x T F L hb c hc hR
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  filter_upwards [(ae_allCharts x.primary c _).1 K bound, ae_restrict_mem hS, ae_restrict_of_ae (P2263.sure_ae hT hF he hm c.key.requests), ae_restrict_of_ae (P1644.set3_ae hT hF he hm),
    ae_restrict_of_ae (P2261.new_ae hT hF he hm c.key.requests), ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P2262.clean_of hT hF hb.1))] with z a1 hz a2 a3 a4 a5 b
  have adm : eventuallyAdmissible x.primary z.1 c.key.requests z.2 := Eventually.mono hz fun j h => h.2.1
  intro n i u l v rev k ω hn hl hrow hL hω
  have hi := (a1 b i u l v rev k hrow).1
  obtain ⟨h1, h2, h3⟩ := one_spot X.scale (a2 adm) a3 a5 (a4 adm) hn hl hi hL hω
  exact ⟨hi, h1, h2, fun α β q1 q2 _ => h3 α β q1 q2⟩

end CriticalFK.P2270
