import CriticalFK.P456IndA
import CriticalFK.P456Boxes
import CriticalFK.P456ChainB

/-! # P456. Induction over the levels -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsBridge IsCauchySide bridgeLaw Nest LChain)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SP} {M : ℝ × ℝ → Measure SP} {e : E} {σ : List ℕ} {k n : ℕ}

/-- The family up to level `n + 1` from the one up to level `n` and the rows of level `n`. -/
def J2 (n : ℕ) (q : ((ℝ × ℝ) × Nest) × (List ℕ → LChain)) : (ℝ × ℝ) × Nest := (q.1.1, fun σ => match σ with
  | [] => q.1.2 []
  | k :: σ => if σ.length = n then q.2 σ k else q.1.2 (k :: σ))
lemma meas_J2 (n : ℕ) : Measurable (J2 n) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun σ => ?_)
  match σ with
  | [] => exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  | k :: σ =>
    by_cases h : σ.length = n
    · have : (fun q : ((ℝ × ℝ) × Nest) × (List ℕ → LChain) => if σ.length = n then q.2 σ k else q.1.2 (k :: σ)) = fun q => q.2 σ k := funext fun q => ite_eq_left h
      exact this ▸ (measurable_pi_apply k).comp ((measurable_pi_apply σ).comp measurable_snd)
    · have : (fun q : ((ℝ × ℝ) × Nest) × (List ℕ → LChain) => if σ.length = n then q.2 σ k else q.1.2 (k :: σ)) = fun q => q.1.2 (k :: σ) := funext fun q => ite_eq_right h
      exact this ▸ (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)

lemma Pn_succ (n : ℕ) (e : E) : Pn (n + 1) e = J2 n (Pn n e, Rn n e) := by
  refine Prod.ext rfl (funext fun σ => ?_)
  match σ with
  | [] => rfl
  | k :: σ =>
    change (if σ.length + 1 ≤ n + 1 then Nn e (k :: σ) else none) = if σ.length = n then Rn n e σ k else if σ.length + 1 ≤ n then Nn e (k :: σ) else none
    by_cases h : σ.length = n
    · have : Rn n e σ = (Nn e).row σ := ite_eq_left h
      rw [ite_eq_left h, ite_eq_left (by omega), this]; rfl
    · by_cases h' : σ.length + 1 ≤ n
      · rw [ite_eq_right h, ite_eq_left h', ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right h', ite_eq_right (by omega)]

lemma meas_prodS (S : Finset (List ℕ)) {q : List ℕ → ℝ × E → ℝ≥0∞} (hq : ∀ τ, Measurable (q τ)) :
    Measurable fun e : E => ∏ τ ∈ S, (Nd e τ).elim 1 fun z => q τ z.2 :=
  Finset.measurable_prod _ fun τ _ => measurable_elim (meas_Nd τ) measurable_const (f := fun _ z => q τ z.2) ((hq τ).comp (by fun_prop))

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

lemma fin_ex2 : ∫⁻ e, ex2 1 1 e.1 ∂bridgeLaw n1 M ≠ ⊤ := by
  have h3 := fin_Pb h1 h2 hμ hm hb false
  rw [Pb, lintegral_map meas_wt (meas_Nb false)] at h3
  refine ne_of_eq_of_ne (lintegral_congr_ae ((ae_GE' h1 h2 hμ hm hb).mono fun e he => ?_)) h3.ne
  exact he.wt_eq.symm

theorem HI_succ (hn : n ≠ 0) (H : HI n1 n3 c M n) : HI n1 n3 c M (n + 1) := by
  intro S hS h hh hh1 G hG
  have a1 : ∀ τ, Measurable fun y : ℝ × E => h τ y.2 := fun τ => (hh τ).comp measurable_snd
  have a2 : ∀ τ, Measurable fun y : ℝ × E => Kh n1 n3 c M (h τ) (sy y) := fun τ => (meas_Kh hm hb (hh τ)).comp meas_sy
  have mw : Measurable fun e : E => ex2 1 1 e.1 := (meas_ex2 1 1).comp measurable_fst
  let W1 : E → ℝ≥0∞ := fun e => ex2 1 1 e.1 * ∏ τ ∈ S, (Nd e τ).elim 1 fun z => h τ z.2.2
  let W2 : E → ℝ≥0∞ := fun e => ex2 1 1 e.1 * ∏ τ ∈ S, (Nd e τ).elim 1 fun z => Kh n1 n3 c M (h τ) (sy z.2)
  have mW1 : Measurable W1 := mw.mul (meas_prodS S a1)
  have mW2 : Measurable W2 := mw.mul (meas_prodS S a2)
  have hfin : ∫⁻ e, W1 e ∂bridgeLaw n1 M ≠ ⊤ := by
    refine ne_top_of_le_ne_top (fin_ex2 h1 h2 hμ hm hb) (lintegral_mono fun e => ?_)
    exact mul_le_of_le_one_right' (Finset.prod_le_one' fun τ _ => elim_le fun z => hh1 τ _)
  have hbox := box_ext mW1 mW2 hfin (meas_Pn n) (meas_Rn n) (fun A P t hA ht => by
    have mg : Measurable fun q : (ℝ × ℝ) × Nest => ex2 1 1 q.1 * A.indicator (1 : (ℝ × ℝ) × Nest → ℝ≥0∞) q :=
      ((meas_ex2 1 1).comp measurable_fst).mul (measurable_one.indicator hA)
    have h3 := HI_rect h1 h2 hμ hm hb hn H hS hh hh1 mg P ht
    have r : ∀ a b c d : ℝ≥0∞, a * b * (c * d) = a * c * d * b := fun a b c d => by ring
    refine Eq.trans (lintegral_congr fun e => ?_) (h3.trans (lintegral_congr fun e => ?_))
    · exact r _ _ _ _
    · exact (r _ _ _ _).symm)
    (G := fun q => ex2 (-1) (-1) q.1.1 * G (J2 n q)) (((meas_ex2 _ _).comp (measurable_fst.comp measurable_fst)).mul (hG.comp (meas_J2 n)))
  have r2 : ∀ (e : E) (x : ℝ≥0∞), ex2 1 1 e.1 * x * (ex2 (-1) (-1) (Pn n e).1 * G (J2 n (Pn n e, Rn n e))) = G (Pn (n + 1) e) * x := fun e x => by
    rw [← Pn_succ]
    change ex2 1 1 e.1 * x * (ex2 (-1) (-1) e.1 * G (Pn (n + 1) e)) = _
    calc _ = (ex2 1 1 e.1 * ex2 (-1) (-1) e.1) * (G (Pn (n + 1) e) * x) := by ring
      _ = _ := by rw [ex2_inv, one_mul]
  refine Eq.trans (lintegral_congr fun e => ?_) (hbox.trans (lintegral_congr fun e => ?_))
  · exact (r2 e _).symm
  · exact r2 e _

/-- **Given the lengths up to level `n + 1` the insides at this level are independent.** -/
theorem HI_all (n : ℕ) : HI n1 n3 c M (n + 1) := by
  induction n with
  | zero => exact HI_one h1 h2 hμ hm hb
  | succ n ih => exact HI_succ h1 h2 hμ hm hb n.succ_ne_zero ih

end

end CriticalFK.P456
