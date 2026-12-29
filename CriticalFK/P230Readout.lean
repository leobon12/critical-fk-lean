import CriticalFK.P230Run
import CriticalFK.P230Repairs

/-! P230: what a matched segment reads from a rescaled run (deterministic). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S07 S11

variable {b : ℝ≥0} {B B' C C' : CriticalBranch}

theorem Rescaled.symm {v w : CornerPath} (h : Rescaled b v w) (hb : 0 < b) : Rescaled b⁻¹ w v := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  refine ⟨?_, fun t => ?_⟩
  · rw [h.1, ENNReal.coe_inv hb.ne', ← mul_assoc, ENNReal.inv_mul_cancel hb' ENNReal.coe_ne_top,
      one_mul]
  · have := h.2 (b⁻¹ * t)
    rw [mul_inv_cancel_left₀ hb.ne'] at this
    rw [this, smul_smul, NNReal.coe_inv, inv_mul_cancel₀ (NNReal.coe_pos.2 hb).ne', one_smul]

theorem RunScaled.symm (h : RunScaled b B B') (hb : 0 < b) : RunScaled b⁻¹ B' B := by
  have e : ∀ t, b * (b⁻¹ * t) = t := mul_inv_cancel_left₀ hb.ne'
  have e' : ∀ t, b⁻¹ * (b * t) = t := inv_mul_cancel_left₀ hb.ne'
  refine ⟨h.path.symm hb, fun t => ?_, fun t => ?_, h.full.symm, fun t X hX => ?_,
    fun t X hX => ?_, fun n c hc => ?_, fun n c hc => ?_⟩
  · rw [← h.trunk, e]
  · rw [← h.complete, e]
  · by_cases hn : ∃ Y, B.exploration.remaining (b⁻¹ * t) = some Y
    · obtain ⟨Y, hY⟩ := hn
      obtain ⟨X', h1, h2, h3, h4⟩ := h.remaining _ _ hY
      rw [e] at h1
      obtain rfl := Option.some.inj (h1.symm.trans hX)
      exact ⟨Y, hY, h2.symm, h3.symm, h4.symm⟩
    · exact (hn (h.remaining' _ _ (by rw [e]; exact hX))).elim
  · obtain ⟨X', h1, -⟩ := h.remaining _ _ hX
    rw [e] at h1
    exact ⟨X', h1⟩
  · obtain ⟨c', h1, h2, h3, h4, h5⟩ := h.offspring' n c hc
    exact ⟨c', h1, by rw [h2, e'], h3.symm, h4.symm, h5.symm⟩
  · obtain ⟨c', h1, h2, h3, h4, h5⟩ := h.offspring n c hc
    exact ⟨c', h1, by rw [h2, e'], h3.symm, h4.symm, h5.symm⟩

theorem RunScaled.segment (h : RunScaled b B B') (f : ℂ → IGBlueprint.Sph) (s t : ℝ≥0) :
    branchSegment B' f (b * s) (b * t) = branchSegment B f s t := by
  unfold branchSegment
  congr 1
  funext u
  rw [← h.trunk]
  congr 2
  have e : ((b * s : ℝ≥0) : ℝ) + u * (((b * t : ℝ≥0) : ℝ) - ((b * s : ℝ≥0) : ℝ)) =
      b * ((s : ℝ) + u * ((t : ℝ) - s)) := by push_cast; ring
  rw [e, Real.toNNReal_mul (NNReal.coe_nonneg b), Real.toNNReal_coe]

theorem RunScaled.fullSegment (h : RunScaled b B B') (f : ℂ → IGBlueprint.Sph) (s t : ℝ≥0) :
    S11.fullSegment B' f (b * s) (b * t) = S11.fullSegment B f s t := by
  unfold S11.fullSegment
  rw [h.full, h.complete, h.complete]

theorem RunScaled.component (h : RunScaled b B B') (hb : 0 < b) {t : ℝ≥0} {a : Side}
    {c : S05.PinchDisk S05.D} (hc : jumpComponent B t a = some c) :
    ∃ c', jumpComponent B' (b * t) a = some c' ∧ c'.positive = c.positive ∧
      c'.chart = c.chart := by
  have hiff : ∀ n, (∃ c, B.exploration.offspring n = some c ∧ c.time = t ∧ c.side = toBool a) ↔
      ∃ c, B'.exploration.offspring n = some c ∧ c.time = b * t ∧ c.side = toBool a := by
    intro n
    constructor
    · rintro ⟨c, h1, rfl, h2⟩
      obtain ⟨c', k1, k2, k3, -⟩ := h.offspring n c h1
      exact ⟨c', k1, k2, k3.trans h2⟩
    · rintro ⟨c', h1, h2, h3⟩
      obtain ⟨c, k1, k2, k3, -⟩ := h.offspring' n c' h1
      exact ⟨c, k1, mul_left_cancel₀ hb.ne' (k2.symm.trans h2), k3.symm.trans h3⟩
  have hex : ∃ n, ∃ c, B.exploration.offspring n = some c ∧ c.time = t ∧ c.side = toBool a := by
    by_contra hn
    unfold jumpComponent at hc
    rw [dite_eq_right hn] at hc
    cases hc
  have hex' := hex
  simp only [hiff] at hex'
  have e : Nat.find hex' = Nat.find hex := Nat.find_congr' fun {n} => (hiff n).symm
  have hc' : B.exploration.offspring (Nat.find hex) = some c := by
    unfold jumpComponent at hc
    rwa [dite_eq_left hex] at hc
  obtain ⟨c', k1, -, -, k4, k5⟩ := h.offspring _ c hc'
  refine ⟨c', ?_, k4, k5⟩
  unfold jumpComponent
  rw [dite_eq_left hex', e]
  exact k1

theorem RunScaled.shared {b₁ b₂ : ℝ≥0} (h₁ : RunScaled b₁ B B') (h₂ : RunScaled b₂ C C')
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) {f g : ℂ → IGBlueprint.Sph} {t u v z : ℝ≥0} {U : IGBlueprint.Window}
    {F G : Finset (ℝ≥0 × Side)} (H : P229.SharedJumps B C f g t u v z U F G) :
    P229.SharedJumps B' C' f g (b₁ * t) (b₁ * u) (b₂ * v) (b₂ * z) U (moveF b₁ F) (moveF b₂ G) := by
  intro r side c' hr hc hF
  obtain ⟨r, rfl⟩ : ∃ r', r = b₁ * r' := ⟨b₁⁻¹ * r, (mul_inv_cancel_left₀ hb₁.ne' r).symm⟩
  have hr' : r ∈ Ioc t u :=
    ⟨lt_of_mul_lt_mul_left' hr.1, (mul_le_mul_iff_right₀ hb₁).1 hr.2⟩
  obtain ⟨c, k1, k2, k3⟩ := (h₁.symm hb₁).component (inv_pos.2 hb₁) hc
  rw [inv_mul_cancel_left₀ hb₁.ne'] at k1
  obtain ⟨h1, q, hq, hG, e, he, h3, h4, h5⟩ := H r side c hr' k1 fun k => hF ((mem_moveF hb₁).2 k)
  obtain ⟨e', l1, l2, l3⟩ := h₂.component hb₂ he
  refine ⟨by rw [← k3]; exact h1, b₂ * q,
    ⟨mul_lt_mul_of_pos_left hq.1 hb₂, mul_le_mul_right hq.2 b₂⟩,
    fun k => hG ((mem_moveF hb₂).1 k), e', l1, ?_, ?_, ?_⟩
  · rw [h₁.trunk, h₂.trunk]; exact h3
  · rw [l2, ← h4, k2]
  · rw [← k3, l3]; exact h5

theorem Rescaled.increment {v w : CornerPath} (h : Rescaled b v w) (hb : 0 < b) (a : Side)
    (s t : ℝ≥0) (F : Finset (ℝ≥0 × Side)) :
    localIncrement w a (b * s) (b * t) (moveF b F) = b * localIncrement v a s t F := by
  unfold localIncrement
  have e : ∑ j ∈ moveF b F, (if j.2 = a ∧ j.1 ∈ Ioc (b * s) (b * t) then sideJump w a j.1 else 0) =
      b * ∑ j ∈ F, if j.2 = a ∧ j.1 ∈ Ioc s t then sideJump v a j.1 else 0 := by
    unfold moveF
    rw [Finset.sum_image fun x _ y _ hxy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      exact Prod.ext (mul_left_cancel₀ hb.ne' h1) h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : b * j.1 ∈ Ioc (b * s) (b * t) ↔ j.1 ∈ Ioc s t :=
      and_congr (mul_lt_mul_iff_right₀ hb) (mul_le_mul_iff_right₀ hb)
    simp only [hi]
    split_ifs
    · exact h.jump hb a _
    · rw [mul_zero]
  rw [e, h.side, h.side]; ring

theorem RunScaled.frontier {b₁ b₂ : ℝ≥0} (h₁ : RunScaled b₁ B B') (h₂ : RunScaled b₂ C C')
    {f g : ℂ → IGBlueprint.Sph} {t v : ℝ≥0} {U : IGBlueprint.Window} (H : SameFrontier B C f g t v U) :
    SameFrontier B' C' f g (b₁ * t) (b₂ * v) U := by
  obtain ⟨X, Y, hX, hY, k⟩ := H
  obtain ⟨X', x1, x2, x3, x4⟩ := h₁.remaining _ _ hX
  obtain ⟨Y', y1, y2, y3, y4⟩ := h₂.remaining _ _ hY
  refine ⟨X', Y', x1, y1, ?_⟩
  rw [x2, x3, x4, y2, y3, y4]
  exact k

end CriticalFK.P230
