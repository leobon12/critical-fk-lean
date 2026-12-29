import CriticalFK.P435Cons
import CriticalFK.P435Masses

/-! P435, second cut, part 22: the right-hand side of `Q7_R` at the scale `l`, as an integral over the two lengths of the chain which follows
the moved bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens consBead chainBy chainLen chainLens chainUpTo chainDensity quadrant viewInput viewCut)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable (w₁ w w' : Win) (Ls : List Tst) (Rs : List (ℕ × Tst))

/-- The left length of a chain. -/
def ql (r : RawChain HField) : ℝ := (chainLen 2 .left r).toReal
theorem measurable_ql : Measurable ql := (P438.measurable_chainLen .left).ennreal_toReal

/-- The mean of the readings on the right, for a trunk of length `u`. -/
def Hf (u : ℝ) : ℝ≥0∞ := ∫⁻ r, rt w' Rs (plainBeads 2 r) ∂chainBy 2 1 .left u

theorem measurable_Hf : Measurable (Hf w' Rs) := measurable_chainBy .left ((measurable_rt w' Rs).comp (measurable_plainBeads 2))

/-- The mean over the chain which follows the moved bead. -/
def Vl (l f T : ℝ) : ℝ≥0∞ := ∫⁻ r, ol l (f + ql r) ∂chainBy 2 1 .right T

theorem measurable_chainBy₂ {X : Type} [MeasurableSpace X] (s : Side) {G : X × RawChain HField → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : X × ℝ => ∫⁻ r, G (p.1, r) ∂chainBy 2 1 s p.2 := by
  have e : ∀ p : X × ℝ, ∫⁻ r, G (p.1, r) ∂chainBy 2 1 s p.2 = _ := fun p => P281.lintegral_chainBy 2 1 s p.2 (hG.comp measurable_prodMk_left)
  rw [funext e]
  have m1 : Measurable fun q : ℝ × RawChain HField => S41.setChainLen 2 s q.1 (S41.upTo 1 q.2) := by
    simp only [P281.setChain_up]
    refine measurable_pi_iff.2 fun n => ?_
    have h1 : Measurable fun q : (ℝ × HField) × ℝ => P281.cutE q.2 q.1 := by
      unfold P281.cutE
      refine Measurable.ite (measurableSet_le measurable_fst.fst measurable_const) (measurable_some.comp ?_) measurable_const
      exact measurable_fst.fst.prodMk (S08I.measurable_shiftBy measurable_fst.snd measurable_snd)
    have h2 : Measurable fun q : ℝ × RawChain HField => P281.amt 2 q.1 (P281.upLen 2 s q.2) :=
      measurable_const.mul (Real.measurable_log.comp (measurable_fst.div ((P281.measurable_upLen 2 s).comp measurable_snd).ennreal_toReal))
    exact (P281.measurable_elim₂ none h1).comp (((measurable_pi_apply n).comp measurable_snd).prodMk h2)
  have m3 : Measurable fun q : (X × ℝ) × RawChain HField => G (q.1.1, S41.setChainLen 2 s q.1.2 (S41.upTo 1 q.2)) := by
    have : Measurable fun q : (X × ℝ) × RawChain HField => (q.1.1, S41.setChainLen 2 s q.1.2 (S41.upTo 1 q.2)) :=
      measurable_fst.fst.prodMk (Measurable.comp (g := fun q : ℝ × RawChain HField => S41.setChainLen 2 s q.1 (S41.upTo 1 q.2))
        (f := fun q : (X × ℝ) × RawChain HField => (q.1.2, q.2)) m1 (measurable_fst.snd.prodMk measurable_snd))
    exact hG.comp this
  have m2 : Measurable fun q : (X × ℝ) × RawChain HField => P281.upLen 2 s q.2 ^ (-S41.rate 2 (2 ^ 2 - 1)) * G (q.1.1, S41.setChainLen 2 s q.1.2 (S41.upTo 1 q.2)) :=
    (((P281.measurable_upLen 2 s).comp measurable_snd).pow_const _).mul m3
  exact (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_snd.pow_const _))).mul m2.lintegral_prod_right'

theorem measurable_Vl (l : ℝ) : Measurable fun p : ℝ × ℝ => Vl l p.1 p.2 :=
  measurable_chainBy₂ .right (G := fun p : ℝ × RawChain HField => ol l (p.1 + ql p.2))
    ((measurable_ol l).comp (measurable_fst.add (measurable_ql.comp measurable_snd)))

variable {w₁ w w' Ls Rs}

/-- The value of the test on the chain with the moved bead in front. -/
theorem rhs_in {h : HField} (M : Mv h) {t : ℝ} (ht : t ∈ Ioo 0 (len 2 .right h).toReal) {T : ℝ} (hT : 0 < T) (l : ℝ) :
    ∫⁻ r, (∫⁻ r', FF w₁ w w' Ls Rs l (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left ((len 2 .right h).toReal - t + T)) ∂chainBy 2 1 .right T =
    w₁.fn (ENNReal.ofReal t) * Ag w Ls (moveStart 2 .right t h) * (Vl l (len 2 .left h).toReal T * Hf w' Rs ((len 2 .right h).toReal - t + T)) := by
  obtain ⟨B, -, b2⟩ := M.move ht.1 ht.2
  have c1 : w₁.fn (ENNReal.ofReal t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (w₁.le _)
  have c2 : Ag w Ls (moveStart 2 .right t h) ≠ ⊤ := ne_top_of_le_ne_top (pb_ne _ _) (Ag_le _ _ _)
  have mo : Measurable fun r => ol l ((len 2 .left h).toReal + ql r) := (measurable_ol l).comp (measurable_const.add measurable_ql)
  have mr : Measurable fun r' : RawChain HField => rt w' Rs (plainBeads 2 r') := (measurable_rt w' Rs).comp (measurable_plainBeads 2)
  have key : ∀ᵐ r ∂chainBy 2 1 .right T, ∫⁻ r', FF w₁ w w' Ls Rs l (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left ((len 2 .right h).toReal - t + T) =
      (w₁.fn (ENNReal.ofReal t) * Ag w Ls (moveStart 2 .right t h) * Hf w' Rs ((len 2 .right h).toReal - t + T)) * ol l ((len 2 .left h).toReal + ql r) := by
    filter_upwards [ae_gc .right hT] with r hr
    have e1 : (tk (plainBeads 2 (consBead (moveStart 2 .right t h) r))).toReal - t = (len 2 .left h).toReal + ql r := by
      rw [tk_cons B hr.1, b2, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨(M.fin _).ne, ENNReal.ofReal_ne_top⟩) (hr.1.fin _).ne,
        ENNReal.toReal_add (M.fin _).ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.1.le]
      unfold ql; ring
    have c3 : ol l ((len 2 .left h).toReal + ql r) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    calc _ = ∫⁻ r', (w₁.fn (ENNReal.ofReal t) * (ol l ((len 2 .left h).toReal + ql r) * Ag w Ls (moveStart 2 .right t h))) * rt w' Rs (plainBeads 2 r')
          ∂chainBy 2 1 .left ((len 2 .right h).toReal - t + T) := by
          refine lintegral_congr fun r' => ?_
          show w₁.fn (ENNReal.ofReal t) * (ol l ((tk (plainBeads 2 (consBead (moveStart 2 .right t h) r))).toReal - t) *
            (lf w Ls (plainBeads 2 (consBead (moveStart 2 .right t h) r)) * rt w' Rs (plainBeads 2 r'))) = _
          rw [e1, lf_cons B.area]; ring
      _ = (w₁.fn (ENNReal.ofReal t) * (ol l ((len 2 .left h).toReal + ql r) * Ag w Ls (moveStart 2 .right t h))) * Hf w' Rs ((len 2 .right h).toReal - t + T) :=
          lintegral_const_mul _ mr
      _ = _ := by ring
  rw [lintegral_congr_ae key, lintegral_const_mul _ mo]
  show _ * Vl l _ T = _
  ring

/-- **The integral over the trunk**: a function of the two lengths of the chain. -/
theorem E_eq (l f m : ℝ) : ∫⁻ T in Ioi 0, Vl l f T * Hf w' Rs (m + T) =
    ∫⁻ p in quadrant, chainDensity 2 1 p * (ol l (f + p.1) * Hf w' Rs (m + p.2)) := by
  have h := P434.q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  obtain ⟨-, -, -, k4, k5, -⟩ := h
  have mH := measurable_Hf w' Rs
  let F : Chain (Bead 2) → ℝ≥0∞ := fun x => ol l (f + (tk x).toReal) * Hf w' Rs (m + (bb .right (0, one) x).toReal)
  have mF : Measurable F := ((measurable_ol l).comp (measurable_const.add measurable_tk.ennreal_toReal)).mul
    (mH.comp (measurable_const.add (measurable_bb .right _).ennreal_toReal))
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun p => ol l (f + p.1) * Hf w' Rs (m + p.2)
  have mΦ : Measurable Φ := ((measurable_ol l).comp (measurable_const.add measurable_fst)).mul (mH.comp (measurable_const.add measurable_snd))
  have e1 : ∫⁻ r, F (plainBeads 2 r) ∂chainUpTo 2 1 = ∫⁻ p in quadrant, chainDensity 2 1 p * Φ p := by
    have : ∫⁻ r, F (plainBeads 2 r) ∂chainUpTo 2 1 = ∫⁻ r, Φ (chainLens 2 r) ∂chainUpTo 2 1 :=
      lintegral_congr_ae (ae_gc_up.mono fun r hr => by
        show ol l (f + (tk (plainBeads 2 r)).toReal) * Hf w' Rs (m + (bb .right (0, one) (plainBeads 2 r)).toReal) = _
        rw [hr.tk, hr.total]; rfl)
    rw [this, ← lintegral_map mΦ measurable_chainLens, k5]
    exact lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) mΦ
  rw [← e1, k4 .right F mF]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have hT : 0 < T := hT
  have mo : Measurable fun r => ol l (f + ql r) := (measurable_ol l).comp (measurable_const.add measurable_ql)
  have e2 : ∫⁻ r, F (plainBeads 2 r) ∂chainBy 2 1 .right T = ∫⁻ r, ol l (f + ql r) * Hf w' Rs (m + T) ∂chainBy 2 1 .right T :=
    lintegral_congr_ae ((ae_gc .right hT).mono fun r hr => by
      show ol l (f + (tk (plainBeads 2 r)).toReal) * Hf w' Rs (m + (bb .right (0, one) (plainBeads 2 r)).toReal) = _
      rw [hr.1.tk, hr.1.total, hr.2, ENNReal.toReal_ofReal hT.le]; rfl)
  refine Eq.trans ?_ e2.symm
  rw [lintegral_mul_const _ mo]; rfl

end CriticalFK.P435
