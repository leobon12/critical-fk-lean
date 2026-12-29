import CriticalFK.P229Clock
import CriticalFK.S11StatementsClocks

/-! P230: the counts, the uniform clock and the elapsed clock of a length path which is
rescaled in space and time by the same factor. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S07 S11

/-- `w` is the path `t ↦ b v(t/b)` with lifetime `b ζ`. -/
def Rescaled (b : ℝ≥0) (v w : CornerPath) : Prop :=
  w.1 = (b : ℝ≥0∞) * v.1 ∧ ∀ t : ℝ≥0, w.2.val (b * t) = (b : ℝ) • v.2.val t

variable {b : ℝ≥0} {v w : CornerPath}

theorem Rescaled.side (h : Rescaled b v w) (a : Side) (t : ℝ≥0) :
    sidePath w a (b * t) = b * sidePath v a t := by
  unfold sidePath
  rw [h.2]
  cases a <;> rfl

/-- Multiplication by `b` as an order isomorphism. -/
def mulIso (b : ℝ≥0) (hb : 0 < b) : ℝ≥0 ≃o ℝ≥0 where
  toFun t := b * t
  invFun t := b⁻¹ * t
  left_inv t := inv_mul_cancel_left₀ hb.ne' t
  right_inv t := mul_inv_cancel_left₀ hb.ne' t
  map_rel_iff' := by
    intro s t
    exact mul_le_mul_iff_right₀ hb

theorem Rescaled.left (h : Rescaled b v w) (hb : 0 < b) (a : Side) (t : ℝ≥0) :
    sideLeft w a (b * t) = b * sideLeft v a t := by
  have hv : Tendsto (sidePath v a) (𝓝[<] t) (𝓝 (sideLeft v a t)) :=
    (P164.coord_cadlag a v.2).tendsto_nhdsLT_leftLim t
  have hw : Tendsto (sidePath w a) (𝓝[<] (b * t)) (𝓝 (sideLeft w a (b * t))) :=
    (P164.coord_cadlag a w.2).tendsto_nhdsLT_leftLim _
  rcases eq_or_ne t 0 with rfl | ht
  · have e1 : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    unfold sideLeft
    rw [mul_zero, leftLim_eq_of_eq_bot _ e1, leftLim_eq_of_eq_bot _ e1]
    simpa using h.side a 0
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    have hm : Tendsto (fun s => b * s) (𝓝[<] t) (𝓝[<] (b * t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).continuousWithinAt) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_lt_mul_of_pos_left hs hb
    refine tendsto_nhds_unique (hw.comp hm) ?_
    refine (hv.const_mul (b : ℝ)).congr fun s => ?_
    exact (h.side a s).symm

theorem Rescaled.jump (h : Rescaled b v w) (hb : 0 < b) (a : Side) (t : ℝ≥0) :
    sideJump w a (b * t) = b * sideJump v a t := by
  unfold sideJump
  rw [h.side, h.left hb]; ring

theorem Rescaled.lt_life (h : Rescaled b v w) (hb : 0 < b) (t : ℝ≥0) :
    ((b * t : ℝ≥0) : ℝ≥0∞) < w.1 ↔ (t : ℝ≥0∞) < v.1 := by
  rw [h.1, ENNReal.coe_mul]
  exact ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hb.ne') ENNReal.coe_ne_top

/-- Move the removed jumps. -/
def moveF (b : ℝ≥0) (F : Finset (ℝ≥0 × Side)) : Finset (ℝ≥0 × Side) :=
  F.image fun p => (b * p.1, p.2)

theorem mem_moveF (hb : 0 < b) {F : Finset (ℝ≥0 × Side)} {t : ℝ≥0} {a : Side} :
    (b * t, a) ∈ moveF b F ↔ (t, a) ∈ F := by
  unfold moveF
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨s, a'⟩, hs, he⟩
    obtain ⟨h1, rfl⟩ := Prod.mk.inj he
    rwa [← mul_left_cancel₀ hb.ne' h1]
  · exact fun h => ⟨_, h, rfl⟩

theorem moveF_back (hb : 0 < b) (F : Finset (ℝ≥0 × Side)) : moveF b (moveF b⁻¹ F) = F := by
  unfold moveF
  rw [Finset.image_image]
  have e : ((fun p : ℝ≥0 × Side => (b * p.1, p.2)) ∘ fun p => (b⁻¹ * p.1, p.2)) = id := by
    funext p
    simp [mul_inv_cancel_left₀ hb.ne']
  rw [e, Finset.image_id]

theorem Rescaled.count (h : Rescaled b v w) (hb : 0 < b) (a : Side) (s t : ℝ≥0) (ε : ℝ)
    (F : Finset (ℝ≥0 × Side)) :
    positiveJumpCount w a (b * s) (b * t) ε (moveF b F) = positiveJumpCount v a s t (ε / b) F := by
  have hb' : (0 : ℝ) < b := hb
  unfold positiveJumpCount
  congr 1
  refine (ncard_congr (fun u _ => b * u) ?_ ?_ ?_).symm
  · rintro u ⟨h1, h2, h3, h4⟩
    refine ⟨⟨mul_lt_mul_of_pos_left h1.1 hb, mul_le_mul_right h1.2 b⟩, (h.lt_life hb u).2 h2, ?_,
      fun k => h4 ((mem_moveF hb).1 k)⟩
    rw [h.jump hb, mul_comm]
    exact (div_lt_iff₀ hb').1 h3
  · intro u u' _ _ e
    exact mul_left_cancel₀ hb.ne' e
  · rintro u ⟨h1, h2, h3, h4⟩
    obtain ⟨u, rfl⟩ : ∃ u', u = b * u' := ⟨b⁻¹ * u, (mul_inv_cancel_left₀ hb.ne' u).symm⟩
    refine ⟨u, ⟨⟨lt_of_mul_lt_mul_left' h1.1, (mul_le_mul_iff_right₀ hb).1 h1.2⟩,
      (h.lt_life hb u).1 h2, ?_, fun k => h4 ((mem_moveF hb).2 k)⟩, rfl⟩
    rw [h.jump hb, mul_comm] at h3
    exact (div_lt_iff₀ hb').2 h3

/-- The uniform clock of the rescaled path. -/
theorem Rescaled.clock (h : Rescaled b v w) (hb : 0 < b) {T : ℝ≥0} (H : UniformClock v T) :
    UniformClock w (b * T) := by
  have hb' : (0 : ℝ) < b := hb
  intro F η hη
  obtain ⟨δ, hδ, k⟩ := H (moveF b⁻¹ F) (η / b) (by positivity)
  refine ⟨b * δ, by positivity, fun ε hε s hs t ht => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ u', s = b * u' := ⟨b⁻¹ * s, (mul_inv_cancel_left₀ hb.ne' s).symm⟩
  obtain ⟨t, rfl⟩ : ∃ u', t = b * u' := ⟨b⁻¹ * t, (mul_inv_cancel_left₀ hb.ne' t).symm⟩
  have hst : s ≤ t := (mul_le_mul_iff_right₀ hb).1 ht.1
  have htT : t ≤ T := (mul_le_mul_iff_right₀ hb).1 ht.2
  have hk := k (ε / b) ⟨div_pos hε.1 hb', by
    rw [div_lt_iff₀ hb', mul_comm]; exact hε.2⟩ s ⟨zero_le, hst.trans htT⟩ t ⟨hst, htT⟩
  have e1 : ((b * t - b * s : ℝ≥0) : ℝ) = b * ((t - s : ℝ≥0) : ℝ) := by
    rw [← mul_tsub]; push_cast; rfl
  have hc : ∀ a, positiveJumpCount w a (b * s) (b * t) ε F =
      positiveJumpCount v a s t (ε / b) (moveF b⁻¹ F) := fun a => by
    rw [← h.count hb, moveF_back hb]
  have key : ∀ x y : ℝ, |x - y| < η / b → |b * x - b * y| < η := fun x y hxy => by
    rw [← mul_sub, abs_mul, abs_of_pos hb', mul_comm]
    exact (lt_div_iff₀ hb').1 hxy
  refine ⟨fun a => ?_, ?_⟩
  · rw [hc, e1]
    convert key _ _ (hk.1 a) using 2
    field_simp
  · unfold bothPositiveCount
    rw [hc, hc, e1]
    convert key _ _ hk.2 using 2
    unfold bothPositiveCount
    field_simp

/-- U6.weylLength-clock from the clock readout. -/
theorem U6_weylLength_clock_of (h : S11.U6_clockReadout) : S11.U6_weylLength_clock := by
  intro z hz b hb
  filter_upwards [h z hz] with v hv w h1 h2 s t hst ht
  have hr : Rescaled b v w := ⟨h1, fun t => by rw [h2, mul_div_cancel_left₀ _ hb.ne']⟩
  rw [P229.elapsedClock_of (mul_le_mul_right hst b) (hr.clock hb (hv.1 t ht)), hv.2 ∅ s t hst ht]
  push_cast; ring

end CriticalFK.P230
