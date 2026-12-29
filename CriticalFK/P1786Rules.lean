import CriticalFK.P1294Match
import CriticalFK.P597Units
import CriticalFK.P599Entry

/-! P1786: rules for entries which do not depend on the units or on the numbering of the transmitted
labels, and the behaviour of jumps and labels under a change of units and a renumbering. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1786
open I01 P559 P1294

/-- An increasing selection of label numbers. -/
def Increasing (s : ℕ → Option ℕ) : Prop :=
  ∀ k l i j, s k = some i → s l = some j → (k < l ↔ i < j)

/-- Every label strictly inside the disk is selected. -/
def Covers (s : ℕ → Option ℕ) (l : Labels) : Prop :=
  ∀ j ρ, l j = .inr ρ → 0 < ρ → ρ < 1 → ∃ k, s k = some j

/-- Marks with the labels renumbered. -/
def markNumber (s : ℕ → Option ℕ) (m : Marks) : Marks :=
  (m.1, m.2.1, relabel s m.2.2.1, relabelPairs s m.2.2.2)

/-- A start rule reads a length, and it does not see labels which have left the rim. -/
structure StartNatural (f : StartRule) : Prop where
  scale : ∀ r : ℝ, 0 < r → ∀ u e, f (convertPayload r u, e) = r⁻¹ • f (u, e)
  number : ∀ u e, e.1 = false → f (u, normalMode e) = f (u, e)

/-- A rule for births: no unit, no numbering, and a label inside the child was inside the parent. -/
structure ChildNatural (g : ChildRule) : Prop where
  scale : ∀ r : ℝ, 0 < r → ∀ w l o (q : ℝ≥0),
    g (convertPath r w, l, o, q) = (g (w, l, o, Real.toNNReal r * q)).map fun m => (r⁻¹ • m.1, m.2)
  number : ∀ s, Increasing s → ∀ w l o q, Covers s l →
    g (w, relabel s l, relabelPairs s o, q) = (g (w, l, o, q)).map fun m => (m.1, markNumber s m.2)
  inside : ∀ w l o q x m, g (w, l, o, q) = some (x, m) → ∀ j ρ, m.2.2.1 j = .inr ρ → 0 < ρ → ρ < 1 →
    ∃ ρ', l j = .inr ρ' ∧ 0 < ρ' ∧ ρ' < 1

/-! ### Labels -/

theorem transmitted_increasing (f : Labels) : Increasing (transmitted f) := by
  intro k l i j hi hj
  rw [P599.transmitted_eq_some] at hi hj
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · have := P599.isNumber_lt hj.1 h1
      rw [hi.2, hj.2] at this; omega
    · subst h1; have := hi.2.symm.trans hj.2; omega
  · intro h
    have := P599.isNumber_lt hi.1 h
    rwa [hi.2, hj.2] at this

theorem transmitted_covers (f : Labels) : Covers (transmitted f) f := by
  intro j ρ h _ h1
  exact ⟨_, (P599.transmitted_eq_some f _ j).2 ⟨by simp [h, onRim, h1], rfl⟩⟩

theorem relabel_eq {α : Type} {s : ℕ → Option ℕ} {l : ℕ → Unit ⊕ α} {k : ℕ} {x : α} :
    relabel s l k = .inr x ↔ ∃ j, s k = some j ∧ l j = .inr x := by
  unfold relabel
  cases s k <;> simp

theorem firstLabel_relabel {s : ℕ → Option ℕ} (hs : Increasing s) {l : Labels} (hc : Covers s l)
    {k : ℕ} {r : ℝ} : FirstLabel (relabel s l) k r ↔ ∃ j, s k = some j ∧ FirstLabel l j r := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨j, hj, hl⟩ := relabel_eq.1 h1
    refine ⟨j, hj, hl, h2, h3, fun i hi x hx hin => ?_⟩
    obtain ⟨k', hk'⟩ := hc i x hx hin.1 hin.2
    exact h4 k' ((hs k' k i j hk' hj).2 hi) x (relabel_eq.2 ⟨i, hk', hx⟩) hin
  · rintro ⟨j, hj, hl, h2, h3, h4⟩
    refine ⟨relabel_eq.2 ⟨j, hj, hl⟩, h2, h3, fun k' hk' x hx => ?_⟩
    obtain ⟨i, hi, hix⟩ := relabel_eq.1 hx
    exact h4 i ((hs k' k i j hi hj).1 hk') x hix

/-! ### Units -/

theorem leftLim_convert {r : ℝ} (hr : 0 < r) (w : S12.SidePath) (t : ℝ≥0) :
    Function.leftLim (fun t => convertPath r w t) t =
      r⁻¹ • Function.leftLim (fun t => w t) (Real.toNNReal r * t) := by
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      rw [show Iio (0 : ℝ≥0) = ∅ from by ext x; simp, nhdsWithin_empty]
    rw [leftLim_eq_of_eq_bot _ h0, mul_zero, leftLim_eq_of_eq_bot _ h0,
      P597.convertPath_apply r hr, mul_zero]
  · have hpos : 0 < t := pos_iff_ne_zero.2 ht
    have n1 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have n2 : (𝓝[<] (Real.toNNReal r * t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, mul_pos hρ hpos⟩
    obtain ⟨v, hv⟩ := w.cadlag.tendsto_nhdsLT (Real.toNNReal r * t)
    rw [leftLim_eq_of_tendsto hv]
    refine leftLim_eq_of_tendsto ?_
    simp only [P597.convertPath_apply r hr]
    refine (hv.comp ?_).const_smul r⁻¹
    apply (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin
    intro s hs
    exact mul_lt_mul_of_pos_left hs hρ

theorem jumpSize_convert {r : ℝ} (hr : 0 < r) (w : S12.SidePath) (t : ℝ≥0) :
    jumpSize (convertPath r w) t = r⁻¹ * jumpSize w (Real.toNNReal r * t) := by
  unfold jumpSize
  rw [leftLim_convert hr, P597.convertPath_apply r hr, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.2 hr).le]

theorem lt_div {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (T : ℝ≥0∞) :
    (t : ℝ≥0∞) < T / ENNReal.ofReal r ↔ ((Real.toNNReal r * t : ℝ≥0) : ℝ≥0∞) < T := by
  rw [ENNReal.lt_div_iff_mul_lt (.inl (by simpa using hr)) (.inl ENNReal.ofReal_ne_top),
    ENNReal.coe_mul, mul_comm]
  rfl

theorem le_div {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (T : ℝ≥0∞) :
    T / ENNReal.ofReal r ≤ (t : ℝ≥0∞) ↔ T ≤ ((Real.toNNReal r * t : ℝ≥0) : ℝ≥0∞) := by
  rw [← not_lt, ← not_lt, lt_div hr]

theorem ranked_convert {r : ℝ} (hr : 0 < r) (w : S12.SidePath) (T : ℝ≥0∞) (k : ℕ) (t : ℝ≥0) :
    RankedJump (convertPath r w) (T / ENNReal.ofReal r) k t ↔ RankedJump w T k (Real.toNNReal r * t) := by
  have hρ : 0 < Real.toNNReal r := Real.toNNReal_pos.2 hr
  have hi : 0 < r⁻¹ := inv_pos.2 hr
  have inj : Function.Injective fun x : ℝ≥0 => Real.toNNReal r * x := mul_right_injective₀ hρ.ne'
  have sur (y : ℝ≥0) : Real.toNNReal r * ((Real.toNNReal r)⁻¹ * y) = y := mul_inv_cancel_left₀ hρ.ne' y
  have im : {x : ℝ≥0 | (x : ℝ≥0∞) < T ∧ jumpSize w (Real.toNNReal r * t) < jumpSize w x} =
      (fun x => Real.toNNReal r * x) '' {x : ℝ≥0 | (x : ℝ≥0∞) < T / ENNReal.ofReal r ∧
        jumpSize (convertPath r w) t < jumpSize (convertPath r w) x} := by
    ext y
    simp only [mem_ofPred_eq, mem_image, lt_div hr, jumpSize_convert hr, mul_lt_mul_iff_right₀ hi]
    constructor
    · intro h; exact ⟨(Real.toNNReal r)⁻¹ * y, by rwa [sur], sur y⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  unfold RankedJump
  rw [im, ncard_image_of_injective _ inj, finite_image_iff inj.injOn, lt_div hr, jumpSize_convert hr,
    mul_pos_iff_of_pos_left hi, mul_pos_iff_of_pos_left hρ]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ⟨fun h y hy he => ?_, fun h x hx he => ?_⟩
  · have := h ((Real.toNNReal r)⁻¹ * y) (by rwa [lt_div hr, sur])
      (by rw [jumpSize_convert hr, sur, he])
    rw [← this, sur]
  · rw [lt_div hr] at hx
    rw [jumpSize_convert hr] at he
    exact inj (h _ hx (mul_left_cancel₀ hi.ne' he))

end CriticalFK.P1786
