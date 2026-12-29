import CriticalFK.P2274Jump
import CriticalFK.P2274Clock
import CriticalFK.P2274Base

/-! P2274, part 5: **one branch** (`run_alike`). The two branches are the same up to a change of time Θ (`P1991.Follows`). Up to the time T the pieces miss the balls, so the jumps are those of r divided
by the unit; so Θ and the sides are determined. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2274
open S11 S07
open P2028 (LocalLengths PiecesIn Clear RunAlike slow ball)
open P1899 (ratio size balls)
open P1602 (shellShift shellSphere)
open P1868 (Full)
open P1552 (life track side jump piece)
open P2042 (Caller Firm)
open P1991 (Follows)

theorem ratio_pos (i : ℕ) : 0 < ratio i := by unfold P1899.ratio; positivity

theorem exp_ratio (i : ℕ) : Real.exp (-Real.log (ratio i)) = (ratio i)⁻¹ := by rw [Real.exp_neg, Real.exp_log (ratio_pos i)]

theorem shell_move (c : S15.GridCode) : shellSphere c = ⇑(P1917.aff (shellShift c) (size c) (P2027.size_ne c)) := by
  rw [P1897.shell_aff c]

/-- A frontier which misses the balls in the shell misses them at the prototype. -/
theorem miss {c : S15.GridCode} {S : Finset ℂ} {ρ : ℝ} {P P' : Set Sph} (e : P' = shellSphere c ⁻¹' P) (h : ∀ s ∈ S, Disjoint (frontier P) (ball c ρ s)) : Disjoint (frontier P') (balls S ρ) := by
  rw [e, shell_move, ← Homeomorph.preimage_frontier]
  refine disjoint_left.2 fun p hp hb => ?_
  obtain ⟨w, hw, rfl⟩ := hb
  obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 hw
  refine disjoint_left.1 (h s hs) hp ?_
  rw [← shell_move]
  exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

variable {c : S15.GridCode} {i : ℕ} {S : Finset ℂ} {ρ : ℝ} {r r' : Full} {n n' j : ℕ} {Θ : ℝ≥0 ≃o ℝ≥0}

theorem jump_div (h : Caller r.2 n j) (h' : Caller r'.2 n' j) (m : K13.Met r.2.1 n) (m' : K13.Met r'.2.1 n')
    (hD : (K13.caller r'.2.1 n').node.domain = P1897.bk (shellShift c) (size c) (K13.caller r.2.1 n).node.domain)
    (hL : RealOff (shellShift c) (size c) S ρ (-Real.log (ratio i)) r.2.1.1.2.1 r'.2.1.1.2.1) {𝒢 : Set S04.DiskState} (l : LocalLengths 𝒢) (g : PiecesIn 𝒢 r) (g' : PiecesIn 𝒢 r')
    (F : Follows (shellSphere c) r.2 n j r'.2 n' j Θ) {u : ℝ≥0} (h0 : 0 < u) (hu : (u : ℝ≥0∞) < life r.2 n j) (σ : S07.Side)
    (hF : jump r.2 n j σ u ≠ 0 → ∀ s ∈ S, Disjoint (frontier (piece r.2 n j σ u)) (ball c ρ s)) : jump r'.2 n' j σ (Θ u) = jump r.2 n j σ u / ratio i := by
  obtain ⟨s1, s2⟩ := F.jump u σ h0 hu
  by_cases hz : jump r.2 n j σ u = 0
  · rw [hz] at s1 s2 ⊢
    rw [zero_div]
    exact le_antisymm (not_lt.1 fun k => lt_irrefl _ (s1.1 k)) (not_lt.1 fun k => lt_irrefl _ (s2.1 k))
  have hz' : jump r'.2 n' j σ (Θ u) ≠ 0 := by
    intro k
    rw [k] at s1 s2
    rcases lt_or_gt_of_ne hz with q | q
    · exact lt_irrefl _ (s2.2 q)
    · exact lt_irrefl _ (s1.2 q)
  have h0' : 0 < Θ u := by rw [← order_zero Θ]; exact Θ.lt_iff_lt.2 h0
  have J : IsJump (branchPath (K13.branchOf r.2.1 n j)) (u, σ) := ⟨h0, hu, hz⟩
  have J' : IsJump (branchPath (K13.branchOf r'.2.1 n' j)) (Θ u, σ) := ⟨h0', (F.life u).2 hu, hz'⟩
  obtain ⟨ch, hc⟩ := P229.component_some h.matched J
  obtain ⟨ch', hc'⟩ := P229.component_some h'.matched J'
  obtain ⟨-, p1, -⟩ := P229.component_jump h.matched hc
  obtain ⟨-, p1', -⟩ := P229.component_jump h'.matched hc'
  obtain ⟨k, k1, -⟩ := P229.component_mem hc
  obtain ⟨k', k1', -⟩ := P229.component_mem hc'
  have e := F.piece u σ h0 hu hz
  have hf := miss e (hF hz)
  rw [P2042.piece_some hc'] at hf
  rw [P2042.piece_some hc, P2042.piece_some hc'] at e
  have key := peri_moved (P2027.size_ne c) h h' hD hL l k1 k1' (g n m j k ch k1) (g' n' m' j k' ch' k1') e hf
  rw [p1, p1', exp_ratio] at key
  change |jump r'.2 n' j σ (Θ u)| = (ratio i)⁻¹ * |jump r.2 n j σ u| at key
  rw [div_eq_inv_mul]
  rcases lt_or_gt_of_ne hz with q | q
  · rw [abs_of_neg q, abs_of_neg (s2.2 q)] at key; linarith
  · rwa [abs_of_pos q, abs_of_pos (s1.2 q)] at key

/-- **One branch.** -/
theorem run_alike (h : Caller r.2 n j) (h' : Caller r'.2 n' j) (f : Firm (K13.branchOf r.2.1 n j)) (f' : Firm (K13.branchOf r'.2.1 n' j)) (m : K13.Met r.2.1 n) (m' : K13.Met r'.2.1 n')
    (hD : (K13.caller r'.2.1 n').node.domain = P1897.bk (shellShift c) (size c) (K13.caller r.2.1 n).node.domain)
    (hL : RealOff (shellShift c) (size c) S ρ (-Real.log (ratio i)) r.2.1.1.2.1 r'.2.1.1.2.1) {𝒢 : Set S04.DiskState} (l : LocalLengths 𝒢) (g : PiecesIn 𝒢 r) (g' : PiecesIn 𝒢 r')
    (F : Follows (shellSphere c) r.2 n j r'.2 n' j Θ) (start : ∀ σ, side r'.2 n' j σ 0 = side r.2 n j σ 0 / ratio i) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < life r.2 n j) (hC : Clear c S ρ r n j T) :
    RunAlike c i r r' n n' j T := by
  have lt : ∀ u ≤ T, (u : ℝ≥0∞) < life r.2 n j := fun u hu => lt_of_le_of_lt (by exact_mod_cast hu) hT
  have hJ : ∀ u, 0 < u → u ≤ T → ∀ σ, jump r'.2 n' j σ (Θ u) = jump r.2 n j σ u / ratio i := fun u h0 hu σ =>
    jump_div h h' m m' hD hL l g g' F h0 (lt u hu) σ fun hz => hC u σ h0 hu hz
  have eΘ : ∀ u ≤ T, Θ u = slow i u := fun u hu => by
    have := clock_div (ratio_pos i) (f.clock.1 u (lt u hu)) (f'.clock.1 (Θ u) ((F.life u).2 (lt u hu))) (lt u hu) ((F.life u).2 (lt u hu)) fun x x0 hx => hJ x x0 (hx.trans hu) .left
    refine NNReal.coe_injective (this.trans ?_)
    unfold P2028.slow P1899.ratio
    push_cast
    rw [div_inv_eq_mul, mul_comm]
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu σ => ?_, fun u hu h0 σ => ?_, fun u hu h0 σ hz => ?_⟩
  · rw [← eΘ u hu]; exact (F.life u).2 (lt u hu)
  · rw [← eΘ u hu]; exact F.track u (lt u hu)
  · rw [← eΘ u hu]
    have := side_div (ratio_pos i) f.recovery f'.recovery (lt u hu) ((F.life u).2 (lt u hu)) σ fun x x0 hx => hJ x x0 (hx.trans hu) σ
    have st := start σ
    change side r'.2 n' j σ (Θ u) - side r'.2 n' j σ 0 = (side r.2 n j σ u - side r.2 n j σ 0) / ratio i at this
    rw [st, sub_div] at this
    linarith
  · rw [← eΘ u hu]; exact hJ u h0 hu σ
  · rw [← eΘ u hu]; exact F.piece u σ h0 (lt u hu) hz

end CriticalFK.P2274
#print axioms CriticalFK.P2274.run_alike
