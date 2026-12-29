import CriticalFK.P285Det
import MoT.S04J1
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! P285, 4: the integrand as a function of a list of labelled points of `Pt = C(Par, ℝ) × (ℝ × ℝ)` (test of the bead,
left length, right length); it is measurable and does not see the enumeration. Only labels `≤ 1` count. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Sk04
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285

abbrev Pt : Type := C(Par, ℝ) × (ℝ × ℝ)

/-- The length of the bank `s`. -/
def pr : Side → ℝ × ℝ → ℝ
  | .left => Prod.fst
  | .right => Prod.snd

theorem continuous_pr (s : Side) : Continuous (pr s) := by
  cases s
  · exact continuous_fst
  · exact continuous_snd

def lb (o : Option (ℝ × Pt)) : ℝ := o.elim 0 Prod.fst
def ln (s : Side) (o : Option (ℝ × Pt)) : ℝ := o.elim 0 fun p => if p.1 ≤ 1 then pr s p.2.2 else 0
def te (o : Option (ℝ × Pt)) : C(Par, ℝ) := o.elim 0 fun p => if p.1 ≤ 1 then p.2.1 else 0

/-- The integrand for a list. -/
def Ph (f : ℝ → ℝ) (T k b : ℝ) (s t : Side) (r : ℕ → Option (ℝ × Pt)) : ℝ :=
  Val f T k b (fun m => lb (r m)) (fun m => ln s (r m)) (fun m => ln s.opp (r m)) (fun m => ln t (r m)) fun m => te (r m)

theorem measurable_le_one : MeasurableSet {p : ℝ × Pt | p.1 ≤ 1} := measurableSet_le measurable_fst measurable_const

theorem measurable_lb : Measurable lb := S04J0.measurable_elim 0 measurable_fst
theorem measurable_ln (s : Side) : Measurable (ln s) := S04J0.measurable_elim 0
  (Measurable.ite measurable_le_one ((continuous_pr s).measurable.comp measurable_snd.snd) measurable_const)
theorem measurable_te : Measurable te := S04J0.measurable_elim 0
  (Measurable.ite measurable_le_one measurable_snd.fst measurable_const)

theorem measurable_tot {S : Type*} [MeasurableSpace S] {x : S → ℕ → ℝ} (hx : ∀ m, Measurable fun r => x r m) :
    Measurable fun r => tot (x r) := Measurable.tsum fun m => (hx m).ennreal_ofReal

theorem measurable_eval : Measurable fun q : C(Par, ℝ) × Par => q.1 q.2 :=
  (ContinuousEval.continuous_eval : Continuous fun q : C(Par, ℝ) × Par => q.1 q.2).measurable

theorem measurable_Ph {f : ℝ → ℝ} (hf : Continuous f) (T k b : ℝ) (s t : Side) : Measurable (Ph f T k b s t) := by
  have hl : ∀ s, ∀ m, Measurable fun r : ℕ → Option (ℝ × Pt) => ln s (r m) := fun s m =>
    (measurable_ln s).comp (measurable_pi_apply m)
  have hb : ∀ m, Measurable fun r : ℕ → Option (ℝ × Pt) => lb (r m) := fun m => measurable_lb.comp (measurable_pi_apply m)
  have ht := measurable_tot (hl s)
  have hto := measurable_tot (hl s.opp)
  have hR : Measurable fun r : ℕ → Option (ℝ × Pt) => T / (tot fun m => ln s (r m)).toReal := ht.ennreal_toReal.const_div T
  have hpar : ∀ m, Measurable fun r : ℕ → Option (ℝ × Pt) =>
      par k (T / (tot fun m => ln s (r m)).toReal) (fun m => lb (r m)) (fun m => ln t (r m)) m := by
    intro m
    have h1 : Measurable fun r : ℕ → Option (ℝ × Pt) => bef (fun m => lb (r m)) (fun m => ln t (r m)) (lb (r m)) :=
      Measurable.tsum fun j => Measurable.ite (measurableSet_lt (hb j) (hb m)) (hl t j).ennreal_ofReal measurable_const
    exact (h1.ennreal_toReal.mul hR).prodMk ((hR.log.const_mul k).prodMk hR)
  have he : Measurable fun r : ℕ → Option (ℝ × Pt) =>
      enr k (T / (tot fun m => ln s (r m)).toReal) (fun m => lb (r m)) (fun m => ln t (r m)) fun m => te (r m) :=
    Measurable.tsum fun m => (measurable_eval.comp
      ((measurable_te.comp (measurable_pi_apply m)).prodMk (hpar m))).ennreal_ofReal
  unfold Ph Val
  exact (ht.pow_const _).ennreal_toReal.mul ((hf.measurable.comp (hto.ennreal_toReal.mul hR)).mul
    (Real.measurable_exp.comp he.ennreal_toReal.neg))

theorem tsum_same {X : Type} {r s : ℕ → Option X} (h : SamePoints r s) (φ : Option X → ℝ≥0∞) (h0 : φ none = 0) :
    ∑' m, φ (r m) = ∑' m, φ (s m) := by
  obtain ⟨e, he⟩ := h
  have key : ∀ r : ℕ → Option X, ∑' m, φ (r m) = ∑' m : {n // (r n).isSome}, φ (r m) := fun r => by
    refine (tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome}) (f := fun m => φ (r m)) fun m hm => ?_).symm
    by_contra hc
    have : r m = none := by simpa using hc
    exact hm (by simp only [this, h0])
  rw [key r, key s, ← e.tsum_eq]
  refine tsum_congr fun m => ?_
  have h1 : r m = some ((r m).get m.2) := by simp
  have h2 : s (e m) = some ((s (e m)).get (e m).2) := by simp
  rw [h1, h2, he m]

theorem Ph_inv (f : ℝ → ℝ) (T k b : ℝ) (s t : Side) (r r' : ℕ → Option (ℝ × Pt)) (h : SamePoints r r') :
    Ph f T k b s t r = Ph f T k b s t r' := by
  have h1 : ∀ s, (tot fun m => ln s (r m)) = tot fun m => ln s (r' m) := fun s =>
    tsum_same h (fun o => ENNReal.ofReal (ln s o)) (by simp [ln])
  have h2 : ∀ v, bef (fun m => lb (r m)) (fun m => ln t (r m)) v = bef (fun m => lb (r' m)) (fun m => ln t (r' m)) v := fun v =>
    tsum_same h (fun o => if lb o < v then ENNReal.ofReal (ln t o) else 0) (by simp [ln])
  have h3 : ∀ R, enr k R (fun m => lb (r m)) (fun m => ln t (r m)) (fun m => te (r m)) =
      enr k R (fun m => lb (r' m)) (fun m => ln t (r' m)) fun m => te (r' m) := by
    intro R
    unfold enr par
    simp only [h2]
    exact tsum_same h (fun o => ENNReal.ofReal
      (te o ((bef (fun m => lb (r' m)) (fun m => ln t (r' m)) (lb o)).toReal * R, (k * Real.log R, R)))) (by simp [te])
  unfold Ph Val
  rw [h1, h1, h3]

end CriticalFK.P285
