import CriticalFK.P1700Fan
import CriticalFK.P661Marks
import CriticalFK.P660

/-! P1700: the tree of the pair of fans contains all paths and all turns. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1700
open S07 S48 P661

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem sideOf_sideAddress (s : Bool) (a : List ℕ) : P661.sideOf (sideAddress s a) = (s, a) := by
  cases s
  · cases a <;> rfl
  · rfl

/-- A path is read from its scaled version. -/
theorem path_of_lim {v v' : CornerPath} (hv : CornerRegular v) (hv' : CornerRegular v') (h1 : perimeter v 0 = 1)
    (h1' : perimeter v' 0 = 1) {L L' : ℝ} (hL : 0 < L) (hL' : 0 < L') (h : limPath v L = limPath v' L')
    (ht : ENNReal.ofReal (L * v.1.toReal) = ENNReal.ofReal (L' * v'.1.toReal)) : v = v' := by
  have e : L = L' := by
    have := limPath_start v L
    rw [h, limPath_start, h1, h1'] at this; linarith
  subst e
  have e1 : v.1 = v'.1 := by
    have h2 : L * v.1.toReal = L * v'.1.toReal :=
      (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hL.le ENNReal.toReal_nonneg) (mul_nonneg hL.le ENNReal.toReal_nonneg)).1 ht
    exact (ENNReal.toReal_eq_toReal_iff' hv.2.1.ne hv'.2.1.ne).1 (mul_left_cancel₀ hL.ne' h2)
  refine Prod.ext e1 (Subtype.ext (funext fun u => ?_))
  have h3 := congrArg (fun p : S12.SidePath => p (Real.toNNReal L * u)) h
  have h4 : Real.toNNReal L⁻¹ * (Real.toNNReal L * u) = u := by
    rw [← mul_assoc, ← Real.toNNReal_mul (inv_nonneg.2 hL.le), inv_mul_cancel₀ hL.ne', Real.toNNReal_one, one_mul]
  rw [show (limPath v L) (Real.toNNReal L * u) = _ from limPath_apply _ _ _, show (limPath v' L) (Real.toNNReal L * u) = _ from limPath_apply _ _ _, h4] at h3
  have h5 := congrFun (WithLp.toLp_injective 2 h3)
  exact Prod.ext (mul_left_cancel₀ hL.ne' (h5 0)) (mul_left_cancel₀ hL.ne' (h5 1))

/-- **What the tree tells.** -/
theorem read_tree {Φ : FanSpace T Z} {p p' : P1637.Core Z} (h : P1637.coreTree Φ p = P1637.coreTree Φ p')
    (hr : 0 < p.2.1) (hr' : 0 < p'.2.1) (hg : ∀ s a, P660.GoodStep T (Φ.node (p.2.2 s) a))
    (hg' : ∀ s a, P660.GoodStep T (Φ.node (p'.2.2 s) a)) (s : Bool) :
    Φ.path (p.2.2 s) = Φ.path (p'.2.2 s) ∧ turnAt Φ (p.2.2 s) = turnAt Φ (p'.2.2 s) := by
  have key : ∀ a, Φ.path (p.2.2 s) a = Φ.path (p'.2.2 s) a ∧ turnAt Φ (p.2.2 s) a = turnAt Φ (p'.2.2 s) a := fun a => by
    have h1 : treeLim Φ p (sideAddress s a) = treeLim Φ p' (sideAddress s a) := Sum.inr_injective (congrFun h (sideAddress s a))
    unfold treeLim at h1
    rw [sideOf_sideAddress] at h1
    unfold nodeLim at h1
    simp only [Prod.mk.injEq] at h1
    obtain ⟨-, -, -, h2, h3, -, h4, -⟩ := h1
    have r1 := (hg s a).1
    have r2 := (hg' s a).1
    exact ⟨path_of_lim r1.2.2.1.1 r2.2.2.1.1 r1.2.2.2.2.2.2.2.1 r2.2.2.2.2.2.2.2.1
      (mul_pos hr (P660.size_pos (hg s) a [])) (mul_pos hr' (P660.size_pos (hg' s) a [])) h4 h3, h2⟩
  exact ⟨funext fun a => (key a).1, funext fun a => (key a).2⟩

/-- The common length is positive. -/
theorem length_pos {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ q ∂P1637.coreLaw Φ, 0 < q.2.1 := by
  have hΦ := h.2.2.2.1
  have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  change ∀ᵐ q ∂(fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law))), 0 < q.2.1
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae P660.length_pos)

end CriticalFK.P1700
#print axioms CriticalFK.P1700.read_tree
#print axioms CriticalFK.P1700.length_pos
