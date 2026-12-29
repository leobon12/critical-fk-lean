import CriticalFK.P491PartSources
import CriticalFK.P491CentralBlock

/-! Existence of all blocks at a fixed finite cutoff. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma picked_child_block (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)) (hK : KidsNear T ω L F 𝒦)
    (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    (j : PresentJump T ω) {τ δ ε : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hε : 0 < ε)
    (hbound : τ + 2*δ ≤ ε) :
    ∀ᶠ n in atTop, ∃ c : PickedChild L n j.val,
      Nonempty (LoopBlock (H n) (T.disk ω) (liftFamily T ω 𝒦)
        (c.sources hL F (H n)) (childTargets hL j) τ δ ε) := by
  obtain ⟨d,hj⟩ := Option.isSome_iff_exists.mp j.property
  filter_upwards [level_piece_ratio hL hj one_pos,
    child_block hcap hL F 𝒦 hK H G hG hH j hτ hδ hε hbound] with n hn hm
  obtain ⟨P,h,hp,_⟩ := hn
  exact ⟨⟨P,h,hp⟩,hm P h hp⟩

lemma early_negative_no_ring (hL : Level T ω L) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ j : EarlyChild T ω N, ∀ d, T.piece ω j.val.val = some d →
      d.positive ≠ true → ∀ r : LevelRing L n, r.index ≠ L.step j.val.val n := by
  apply Filter.eventually_all.mpr
  intro j
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp j.val.property
  by_cases hp : d.positive = true
  · exact .of_forall (fun n d' hd' hp' _ _ => hp' ((Option.some.inj (hd.symm.trans hd')) ▸ hp))
  · filter_upwards [fixed_negative_no_ring hL hd hp] with n hn d' hd' hp'
    exact hn

lemma finite_blocks (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)) (hK : KidsNear T ω L F 𝒦)
    (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    (N : ℕ) {τ δ ε : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hε : 0 < ε)
    (hbound : τ + 2*δ ≤ ε) :
    ∀ᶠ n in atTop, ∃ (R : EarlyPositive T ω N → LevelRing L n)
      (C : ∀ j : EarlyChild T ω N, PickedChild L n j.val.val),
      (∀ j, (R j).index = L.step j.val.val n) ∧
      ∀ i, Nonempty (LoopBlock (H n) (T.disk ω) (liftFamily T ω 𝒦)
        (partSources hL F (H n) R C i) (partTargets hL i) τ δ ε) := by
  have hr : ∀ᶠ n in atTop, ∀ j : EarlyPositive T ω N, ∃ r : LevelRing L n,
      r.index = L.step j.val.val n ∧ Nonempty (LoopBlock (H n) (T.disk ω) (liftFamily T ω 𝒦)
        {r.loop hL (H n)} {limitLoops hL (.inl j.val)} τ δ ε) :=
    Filter.eventually_all.mpr (fun j => central_block hcap hL F H G hG hH _ j.val hδ hε hbound)
  have hc : ∀ᶠ n in atTop, ∀ j : EarlyChild T ω N, ∃ c : PickedChild L n j.val.val,
      Nonempty (LoopBlock (H n) (T.disk ω) (liftFamily T ω 𝒦)
        (c.sources hL F (H n)) (childTargets hL j.val) τ δ ε) :=
    Filter.eventually_all.mpr (fun j => picked_child_block hcap hL F 𝒦 hK H G hG hH j.val hτ hδ hε hbound)
  filter_upwards [hr,hc] with n hr hc
  choose R hR hMR using hr
  choose C hMC using hc
  refine ⟨R,C,hR,fun i => ?_⟩
  cases i with
  | inl j => exact hMR j
  | inr j => exact hMC j

end CriticalFK.P491
