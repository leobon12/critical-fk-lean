import CriticalFK.P491FiniteBlocks
import CriticalFK.P491RingTail

/-! One-level loop matching and the complete spatial comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma loops_follow (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)) (hK : KidsNear T ω L F 𝒦)
    (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, LoopsNear ε (liftFamily T ω 𝒦) (H n) (T.disk ω) := by
  let τ := ε/2
  have hτ : 0 < τ := half_pos hε
  obtain ⟨δ₀,hδ₀,hgap₀⟩ := finite_loop_gap hL.2.2.2.1.1.2.2.2.2.1
    (large_occurrences_finite (T.disk ω) hτ)
  let δ := min δ₀ (ε/8)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hd0 : δ ≤ δ₀ := min_le_left _ _
  have hd8 : δ ≤ ε/8 := min_le_right _ _
  have hbound : τ+2*δ ≤ ε := by dsimp only [τ]; linarith
  have hδε : δ ≤ ε := by linarith
  have hgap : ∀ i j : Occurrence (T.disk ω).2,
      τ ≤ (occurrenceLoop i).diameter → τ ≤ (occurrenceLoop j).diameter →
      i ≠ j → 2*δ < dLoop (occurrenceLoop i) (occurrenceLoop j) := by
    intro i j hi hj hij
    exact lt_of_le_of_lt (by linarith : 2*δ ≤ 2*δ₀) (hgap₀ i hi j hj hij)
  obtain ⟨Nr,hr⟩ := tail_ring_small hcap hL F H G hG hH hε
  obtain ⟨Nc,hc⟩ := late_piece_loops_small hcap hL F H G hG hH hε
  obtain ⟨Nt,ht⟩ := limit_loop_tail hL hε
  let N := max Nr (max Nc Nt)
  have hNr : Nr ≤ N := le_max_left _ _
  have hNc : Nc ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hNt : Nt ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [hr,hc,finite_blocks hcap hL F 𝒦 hK H G hG hH N hτ hδ hε hbound,
    early_negative_no_ring hL N] with n hring hchild hblocks hneg
  obtain ⟨R,C,hR,hM⟩ := hblocks
  let M := fun i => (hM i).some
  apply loopsNear_of_blocks M hδε hgap (partTargets_disjoint hL)
  · intro a ha hout
    left
    apply source_outside_parts hL F (H n) R hR C hneg _ _ a ha hout
    · intro k P h hp hex i hi
      exact hchild k P h hp (fun j hj => hex j (hj.trans_le hNc)) i hi
    · intro r hex
      exact hring r (fun j hj => hex j (hj.trans_le hNr))
  · intro b hb
    exact .inl (target_outside_parts hL (fun i hi => ht i (hNt.trans hi)) b hb)

/-- Following comparison maps give the complete one-level spatial comparison. -/
theorem LevelNear_of (hcap : CriticalFK.S48.CapSphere) : CriticalFK.S48.LevelNear := by
  intro Ω _ T ω L hL F 𝒦 hK H G hG hH
  refine ⟨?_,childAgree_follow hcap hL F H G hG hH⟩
  intro ε hε
  filter_upwards [boundary_follow hcap hL F H G hG hH ε hε,
    flags_follow hcap hL F 𝒦 hK H G hG hH ε hε,
    loops_follow hcap hL F 𝒦 hK H G hG hH hε] with n hb hf hl
  exact ⟨hb,hf,hl⟩

end CriticalFK.P491
