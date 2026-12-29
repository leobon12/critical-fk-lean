import CriticalFK.P1772Window
import CriticalFK.P593Jump
import CriticalFK.P1695Chain
import CriticalFK.P1294Defs

/-! P2142: jumps of a clean path from the time θ on, listed by decreasing size, are the ranked jumps of the shifted path. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open S08 I01 P1153
open P1294 (RankedJump jumpSize)

theorem size_G {X : S12.SidePath} {l : ℝ≥0∞} (hR : P1772.Route X l) (u : ℝ≥0) : jumpSize X u = |G X u| := by
  have h : jumpSize X u = ‖P1772.V X u‖ := rfl
  rw [h, ← hR.side u]; simp

theorem size_shift {X Y : S12.SidePath} {θ : ℝ≥0} (hY : ∀ u, Y u = X (θ + u)) {u : ℝ≥0} (hu : 0 < u) : jumpSize Y u = jumpSize X (θ + u) := by
  have h : Function.leftLim (fun r => Y r) u = Function.leftLim (fun r => X r) (θ + u) := by
    refine P1695.left_lim _ hu ?_
    have h1 : Tendsto (fun r => θ + r) (𝓝[<] u) (𝓝[<] (θ + u)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs using add_lt_add_right hs θ
    exact ((P593.to_left X (θ + u)).comp h1).congr fun r => (hY r).symm
  unfold jumpSize; rw [h, hY]

theorem ranked_of {X Y : S12.SidePath} {l D : ℝ≥0∞} {θ : ℝ≥0} (hR : P1772.Route X l) (hY : ∀ u, Y u = X (θ + u))
    (hD : ∀ s : ℝ≥0, G X (θ + s) ≠ 0 → (s : ℝ≥0∞) < D) {τ : ℕ → ℝ≥0} (late : ∀ r, θ < τ r) (jump : ∀ r, G X (τ r) ≠ 0)
    (all : ∀ s, θ < s → G X s ≠ 0 → ∃ r, τ r = s) (anti : StrictAnti fun r => |G X (τ r)|) (r : ℕ) : RankedJump Y D r (τ r - θ) := by
  have hback : ∀ i, θ + (τ i - θ) = τ i := fun i => add_tsub_cancel_of_le (late i).le
  have hpos : ∀ i, 0 < τ i - θ := fun i => tsub_pos_of_lt (late i)
  have hsz : ∀ i, jumpSize Y (τ i - θ) = |G X (τ i)| := fun i => by rw [size_shift hY (hpos i), size_G hR, hback]
  have hlt : ∀ i, ((τ i - θ : ℝ≥0) : ℝ≥0∞) < D := fun i => hD _ (by rw [hback]; exact jump i)
  have hval : ∀ s : ℝ≥0, 0 < jumpSize Y s → ∃ i, τ i - θ = s := fun s hs => by
    have hs0 : 0 < s := pos_iff_ne_zero.2 fun h => by rw [h, P593.size_zero] at hs; exact lt_irrefl _ hs
    rw [size_shift hY hs0, size_G hR] at hs
    obtain ⟨i, hi⟩ := all (θ + s) (lt_add_of_pos_right θ hs0) (abs_pos.1 hs)
    exact ⟨i, by rw [hi, add_tsub_cancel_left]⟩
  have hp : 0 < jumpSize Y (τ r - θ) := by rw [hsz]; exact abs_pos.2 (jump r)
  have hset : {s : ℝ≥0 | (s : ℝ≥0∞) < D ∧ jumpSize Y (τ r - θ) < jumpSize Y s} = (fun i => τ i - θ) '' Iio r := by
    ext s
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨i, rfl⟩ := hval s (hp.trans h)
      rw [hsz, hsz] at h
      exact ⟨i, anti.lt_iff_gt.1 h, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hlt i, by dsimp only; rw [hsz, hsz]; exact anti hi⟩
  have hinj : InjOn (fun i => τ i - θ) (Iio r) := fun i _ i' _ h => by
    have h1 := hsz i
    dsimp only at h
    rw [h, hsz] at h1
    exact (anti.injective h1).symm
  refine ⟨hpos r, hlt r, hp, ?_, ?_, fun s _ h => ?_⟩
  · rw [hset]; exact (finite_Iio r).image _
  · rw [hset, hinj.ncard_image]; simp [Set.ncard_eq_toFinset_card']
  · obtain ⟨i, rfl⟩ := hval s (by rw [h]; exact hp)
    rw [hsz, hsz] at h
    rw [anti.injective h]

end CriticalFK.P2142
#print axioms CriticalFK.P2142.ranked_of
