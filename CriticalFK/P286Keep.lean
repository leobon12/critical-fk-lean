import CriticalFK.P286Tot
import CriticalFK.P286Geo
import CriticalFK.P286Uniq

/-! P286, 24: the parts below two levels; the map which rebuilds a pair of chains from the information. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk15 MoT.S15A4
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

section Gen
variable {X : Type} {f : X → ℝ≥0∞}

theorem pre_keep (r : RawChain X) {t : ℝ≥0∞} {n : ℕ} (hn : rawEnd f r n ≤ t) : rawPre f (rawKeep f t r) n = rawPre f r n := by
  rw [keep_pick]
  refine tsum_congr fun j => (term_pick (p := fun n => rawEnd f r n ≤ t) hn).trans ?_
  by_cases hj : (r j).isSome ∧ lab r j < lab r n
  · have : rawEnd f r j ≤ t := ((pre_add f hj.1 hj.2).trans le_self_add).trans hn
    rw [ite_eq_left hj, ite_eq_left ⟨this, hj⟩]
  · rw [ite_eq_right hj, ite_eq_right fun h' => hj h'.2]

theorem keep_keep {s t : ℝ≥0∞} (h : s ≤ t) (C : Chain X) : Chain.keep f s (Chain.keep f t C) = Chain.keep f s C := by
  refine Quotient.inductionOn C fun r => congrArg Chain.mk (funext fun n => ?_)
  by_cases hn : rawEnd f r n ≤ t
  · have e : rawKeep f t r n = r n := keep_eq hn
    have e2 : rawEnd f (rawKeep f t r) n = rawEnd f r n := by
      unfold rawEnd; rw [pre_keep r hn]; simp only [entry, e]
    show (if rawEnd f (rawKeep f t r) n ≤ s then rawKeep f t r n else none) = if rawEnd f r n ≤ s then r n else none
    rw [e2, e]
  · have e : rawKeep f t r n = none := ite_eq_right hn
    show (if rawEnd f (rawKeep f t r) n ≤ s then rawKeep f t r n else none) = if rawEnd f r n ≤ s then r n else none
    rw [e, ite_eq_right (t := r n) fun h' : rawEnd f r n ≤ s => hn (h'.trans h)]; exact ite_self _
end Gen

variable {γ : ℝ} {c : ℝ≥0∞}

theorem kk_kk (c : ℝ≥0∞) (γ : ℝ) (q t : ℝ) (h : q ≤ t) (x : DD γ) : kk c γ q (kk c γ t x) = kk c γ q x :=
  Prod.ext (keep_keep (ENNReal.ofReal_le_ofReal h) _) (keep_keep (ENNReal.ofReal_le_ofReal h) _)

/-- The pair, rebuilt from its parts below the levels smaller than its length. -/
def JJ (c : ℝ≥0∞) (γ : ℝ) (x : DD γ) : DD γ :=
  (Chain.mk (canon fun j => seen (fl c γ .right) (ell c γ) (kk c γ) Prod.fst j x), Chain.mk (canon fun j => seen (fl c γ .left) (ell c γ) (kk c γ) Prod.snd j x))

theorem meas_JJ (c : ℝ≥0∞) (γ : ℝ) : Measurable[info (ell c γ) (kk c γ)] (JJ c γ) := by
  have a : Measurable[info (ell c γ) (kk c γ)] fun x : DD γ => Chain.mk (canon fun j => seen (fl c γ .right) (ell c γ) (kk c γ) Prod.fst j x) :=
    (Chain.measurable_mk.comp meas_canon).comp (@Measurable.of_eval _ _ _ (info (ell c γ) (kk c γ)) _ _ fun j => meas_seen (meas_fl c γ _) _ _ measurable_fst j)
  have b : Measurable[info (ell c γ) (kk c γ)] fun x : DD γ => Chain.mk (canon fun j => seen (fl c γ .left) (ell c γ) (kk c γ) Prod.snd j x) :=
    (Chain.measurable_mk.comp meas_canon).comp (@Measurable.of_eval _ _ _ (info (ell c γ) (kk c γ)) _ _ fun j => meas_seen (meas_fl c γ _) _ _ measurable_snd j)
  exact @Measurable.prodMk _ (info (ell c γ) (kk c γ)) _ _ _ _ _ _ a b

theorem JJ_eq {x : DD γ} (h1 : Open (fl c γ .right) (ell c γ x) x.1) (h2 : Open (fl c γ .left) (ell c γ x) x.2) : JJ c γ x = x :=
  Prod.ext (seen_eq h1 fun _ => rfl) (seen_eq h2 fun _ => rfl)

end CriticalFK.P286
