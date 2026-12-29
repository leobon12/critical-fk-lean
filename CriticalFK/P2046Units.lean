import CriticalFK.P2046See

/-! P2046: that a hint fits does not depend on the perimeter unit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856
open P1294 (RankedJump jumpSize)

variable {r : ℝ}

/-- The look in another unit. -/
def conv (r : ℝ) (v : Look) : Look := (v.1,convertTree r v.2.1,v.2.2)

theorem conv_back (hr : 0 < r) (v : Look) : conv r⁻¹ (conv r v) = v := by
  refine Prod.ext rfl (Prod.ext (funext fun a => ?_) rfl)
  change ((v.2.1 a).map id (convertNode r)).map id (convertNode r⁻¹) = v.2.1 a
  cases v.2.1 a with
  | inl u => rfl
  | inr w => exact congrArg Sum.inr (P597.convertNode_inv r hr w)

theorem born_conv (hr : 0 < r) (T : S12.PrimaryInput) (a : S12.Address) (i : ℕ) (q : ℝ≥0) :
    Born (pathOf (convertTree r T a)) (lifeOf (convertTree r T a)) i q ↔ Born (pathOf (T a)) (lifeOf (T a)) i (Real.toNNReal r * q) := by
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  unfold convertTree
  cases T a with
  | inl u => exact ⟨fun ⟨s, h, _⟩ => absurd h.2.1 not_lt_zero, fun ⟨s, h, _⟩ => absurd h.2.1 not_lt_zero⟩
  | inr v =>
    change (∃ s, RankedJump (convertPath r v.2.2.2.2.2.2.1) (v.2.2.2.2.1 / ENNReal.ofReal r) i s ∧ s < q) ↔
      ∃ s, RankedJump v.2.2.2.2.2.2.1 v.2.2.2.2.1 i s ∧ s < Real.toNNReal r * q
    simp only [P1786.ranked_convert hr]
    constructor
    · rintro ⟨s, h1, h2⟩; exact ⟨_, h1, mul_lt_mul_of_pos_left h2 hρ⟩
    · rintro ⟨s, h1, h2⟩
      refine ⟨(Real.toNNReal r)⁻¹ * s, by rwa [mul_inv_cancel_left₀ hρ.ne'], ?_⟩
      rwa [inv_mul_lt_iff₀ hρ]

theorem before_conv (hr : 0 < r) (T : S12.PrimaryInput) (a : S12.Address) (i j : ℕ) : Before (convertTree r T) a i j ↔ Before T a i j := by
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  unfold Before convertTree
  cases T a with
  | inl u => exact ⟨fun ⟨s, t, _, h, _⟩ => absurd h.2.1 not_lt_zero, fun ⟨s, t, _, h, _⟩ => absurd h.2.1 not_lt_zero⟩
  | inr v =>
    change (∃ s t : ℝ≥0, s < t ∧ RankedJump (convertPath r v.2.2.2.2.2.2.1) (v.2.2.2.2.1 / ENNReal.ofReal r) i s ∧
        RankedJump (convertPath r v.2.2.2.2.2.2.1) (v.2.2.2.2.1 / ENNReal.ofReal r) j t) ↔
      ∃ s t : ℝ≥0, s < t ∧ RankedJump v.2.2.2.2.2.2.1 v.2.2.2.2.1 i s ∧ RankedJump v.2.2.2.2.2.2.1 v.2.2.2.2.1 j t
    simp only [P1786.ranked_convert hr]
    constructor
    · rintro ⟨s, t, h, h1, h2⟩; exact ⟨_, _, mul_lt_mul_of_pos_left h hρ, h1, h2⟩
    · rintro ⟨s, t, h, h1, h2⟩
      exact ⟨(Real.toNNReal r)⁻¹ * s, (Real.toNNReal r)⁻¹ * t, mul_lt_mul_of_pos_left h (inv_pos.2 hρ),
        by rwa [mul_inv_cancel_left₀ hρ.ne'], by rwa [mul_inv_cancel_left₀ hρ.ne']⟩

theorem old_conv (T : S12.PrimaryInput) (a : S12.Address) : Old (convertTree r T) a ↔ Old T a := by
  have h (b : S12.Address) : I01.nodeSource (convertTree r T b) = I01.nodeSource (T b) := by
    unfold convertTree; cases T b <;> rfl
  unfold Old; simp only [h]

theorem labels_conv (T : S12.PrimaryInput) (a : S12.Address) : labelsOf (convertTree r T a) = labelsOf (T a) := by
  unfold convertTree; cases T a <;> rfl

theorem shown_conv (hr : 0 < r) {h : Table} {v : Look} (g : Shown h v) : Shown h (conv r v) := by
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have e (a : S12.Address) : P1295.nodePerim ((conv r v).2.1 a) = r⁻¹ * P1295.nodePerim (v.2.1 a) := P1783.perim_convert hr v.2.1 a
  refine ⟨g.root, g.once, fun q hq => ?_, g.closed, fun a i p q Bs hm => ?_, g.balls, fun q hq j B hj hB => ?_⟩
  · rw [e]; exact mul_pos hi (g.nodes q hq)
  · obtain ⟨h1, h2⟩ := g.window a i p q Bs hm
    refine ⟨h1, fun j => ?_⟩
    have := h2 j
    simp only [e, mul_left_comm _ r⁻¹, mul_lt_mul_iff_right₀ hi]
    exact this
  · have h1 : {i | Listed h q.1 i ∧ Before (conv r v).2.1 q.1 i j} = {i | Listed h q.1 i ∧ Before v.2.1 q.1 i j} := by
      ext i; exact and_congr_right fun _ => before_conv hr _ _ _ _
    rw [h1] at hB
    exact g.inside q hq j B hj hB

theorem guided_conv (hr : 0 < r) {h : Table} {g : Guide} {v : Look} (G : Guided h g v) : Guided h g (conv r v) := by
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have hl (a : S12.Address) : labelsOf ((conv r v).2.1 a) = labelsOf (v.2.1 a) := labels_conv _ _
  refine ⟨G.sign, G.tol, G.close, G.between, fun hv q hq ho => ?_, fun hv q hq ho => ?_, fun hv q hq ho i hL => ?_⟩
  · rw [hl]; exact G.apart hv q hq ((old_conv _ _).1 ho)
  · rw [hl]; exact G.seen hv q hq ((old_conv _ _).1 ho)
  · obtain ⟨u, h1, h2⟩ := G.room hv q hq ((old_conv _ _).1 ho) i hL
    refine ⟨(Real.toNNReal r)⁻¹ * u, (born_conv hr _ _ _ _).2 (by rwa [mul_inv_cancel_left₀ hρ.ne']), fun t ht o => ?_⟩
    have h3 := h2 (Real.toNNReal r * t) (by rwa [← lt_inv_mul_iff₀ hρ]) o
    have e1 : P1295.nodePerim ((conv r v).2.1 []) = r⁻¹ * P1295.nodePerim (v.2.1 []) := P1783.perim_convert hr v.2.1 []
    have e2 : pathOf ((conv r v).2.1 q.1) t o = r⁻¹ * pathOf (v.2.1 q.1) (Real.toNNReal r * t) o := by
      obtain ⟨s, hs, -⟩ := h1
      change pathOf (convertTree r v.2.1 q.1) t o = _
      unfold convertTree
      cases hv : v.2.1 q.1 with
      | inl w => rw [hv] at hs; exact absurd hs.2.1 not_lt_zero
      | inr w => 
        change convertPath r w.2.2.2.2.2.2.1 t o = _
        rw [P597.convertPath_apply r hr]; rfl
    rw [e1, e2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 hi.le

theorem fits_conv (hr : 0 < r) (n : ℕ) (t : Hint) (v : Look) : Fits n t (conv r v) ↔ Fits n t v := by
  have key : ∀ {r : ℝ}, 0 < r → ∀ v, Fits n t v → Fits n t (conv r v) := by
    intro r hr v h
    rcases t with _ | ⟨h', g⟩
    · change (v.2.1 []).map id (convertNode r) = .inl ()
      rw [show v.2.1 [] = .inl () from h]; rfl
    · exact ⟨shown_conv hr h.1, guided_conv hr h.2.1, h.2.2⟩
  exact ⟨fun h => conv_back hr v ▸ key (inv_pos.2 hr) _ h, key hr v⟩

theorem look_convert (e : ℕ) (r : ℝ) (σ : LocalSignature) : look e (convertSignature r σ) = conv r (look e σ) := rfl

end CriticalFK.P2046
#print axioms CriticalFK.P2046.fits_conv
