import CriticalFK.P73ReturnRetraction
import CriticalFK.P84Return

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv P84 P84.RingData

variable {R I : Type} [Finite R] [Finite I] (G : RingData R I)

def ringOnlyFlip : Perm G.Y := G.flipP * sumCongr G.a⁻¹ (Equiv.refl (I × Bool))

def ringCutFace : Perm G.Y := G.nextP * ringOnlyFlip G

def ringRetract : G.Y → R
  | .inl x => x
  | .inr (i, true) => G.b (G.s i)
  | .inr (i, false) => G.r i

theorem ringOnlyFlip_old (x : R) : ringOnlyFlip G (.inl x) = .inl x := by
  change Sum.inl (G.a (G.a⁻¹ x)) = _
  exact congrArg Sum.inl (G.a.apply_symm_apply x)

theorem ringOnlyFlip_link (i : I) (b : Bool) :
    ringOnlyFlip G (.inr (i, b)) = G.gFlip (.inr (i, b)) := rfl

theorem ringRetract_first (x : R) : ringRetract G (ringCutFace G (.inl x)) = G.p x := by
  change ringRetract G (G.gNext (ringOnlyFlip G (.inl x))) = _
  rw [ringOnlyFlip_old]
  by_cases hx : ∃ i, G.base i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [G.gNext_base]
    cases hw : G.w i
    · exact (G.r_false i hw).2.symm
    · exact (G.b_true i hw).2
  · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]; rfl

theorem ringRetract_skip (i : I) (b : Bool) :
    ringRetract G (ringCutFace G (.inr (i,b))) = ringRetract G (.inr (i,b)) := by
  cases b
  · change ringRetract G (G.gNext (.inr (G.s⁻¹ i, true))) = G.r i
    cases hw : G.w (G.s⁻¹ i)
    · have hn := G.gNext_diff (G.s⁻¹ i)
      simp only [hw, Bool.not_false, Bool.not_true] at hn
      rw [hn]
      change G.base (G.s⁻¹ i) = G.r i
      rw [← (G.r_false _ hw).1, G.s_inv]
    · have hn := G.gNext_same (G.s⁻¹ i)
      simp only [hw, Bool.not_false, Bool.not_true] at hn
      rw [hn]
      change G.r (G.s⁻¹ i) = G.r i
      exact (G.r_true _ hw).symm.trans (congrArg G.r (G.s_inv i))
  · change ringRetract G (G.gNext (.inr (G.s i, false))) = G.b (G.s i)
    cases hw : G.w (G.s i)
    · have hn := G.gNext_same (G.s i)
      simp only [hw, Bool.not_false, Bool.not_true] at hn
      rw [hn]
      exact G.b_false _ hw
    · have hn := G.gNext_diff (G.s i)
      simp only [hw, Bool.not_false, Bool.not_true] at hn
      rw [hn]
      exact (G.b_true _ hw).1.symm

#print axioms ringRetract_skip
end CriticalFK.P73
