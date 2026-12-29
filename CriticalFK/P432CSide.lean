import CriticalFK.P432CDef

/-! P432, part 18 (second side): one bead chosen in each of the two lists. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3 afterBead beforeBead weldInt moveStart)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField} {F : ℝ × Cn × Cn → ℝ≥0∞}

def ww (u : ℝ) : ℝ≥0∞ := if 0 < u then ENNReal.ofReal (u ^ (-(1 / 2) : ℝ)) else 0
theorem measurable_ww : Measurable ww := mite measurableSet_Ioi ((measurable_id.pow_const _).ennreal_ofReal)

/-- The factor of the second side, up to the constant. -/
def Ac (hG : Ok3 G) (M t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r, ∫⁻ h, ww (tl hG .left (plainBeads 2 r) + rl .left h - t) * ll M (tl hG .right (plainBeads 2 r), rl .right h, t) ∂D3 ∂D1

def E3 (hG : Ok3 G) (M : ℝ) (F : ℝ × Cn × Cn → ℝ≥0∞) (q : (ℝ × Unit) × Cn × HField × Cn) : ℝ≥0∞ :=
  P291.mass .left (fun y => E1b hG M F (y, q.2)) q.1.1

theorem measurable_E3 (hG : Ok3 G) (M : ℝ) (hF : Measurable F) : Measurable (E3 hG M F) :=
  Measurable.comp (g := fun q : ℝ × Cn × HField × Cn => P291.mass .left (fun y => E1b hG M F (y, q.2)) q.1)
    (f := fun q : (ℝ × Unit) × Cn × HField × Cn => (q.1.1, q.2))
    (measurable_mass₂ (Y := Cn × HField × Cn) .left (H := fun q => E1b hG M F (q.2, q.1)) ((measurable_E1b hG M hF).comp measurable_swap))
    (measurable_fst.fst.prodMk measurable_snd)

theorem inv_E3 (hG : Ok3 G) (M : ℝ) : DInv (E3 hG M F) := fun _ A B a ha h =>
  lintegral_congr fun r => inv_E1b hG M (plainBeads 2 r) A B a ha h

theorem inner_pal (hG : Ok3 G) (M : ℝ) (hF : Measurable F) (T : ℝ) (x : Cn) :
    ∫⁻ r', (∫⁻ u : ℝ, Uc hG M F ((x, plainBeads 2 r'), u)) ∂chainBy 2 1 .left T = pal (E3 hG M F) ((T, ()), x) := by
  simp only [Uc_int hG M hF]
  exact pal_int (Y := Unit) (chainBy 2 1 .left T) (E := fun q => E1b hG M F (plainBeads 2 q.1.2, q.2))
    ((measurable_E1b hG M hF).comp (((measurable_plainBeads 2).comp measurable_fst.snd).prodMk measurable_snd)) () x

/-- Chosen bead in the first list. -/
theorem first_palm (hG : Ok3 G) (M : ℝ) (hF : Measurable F) :
    weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) (fun r r' => ∫⁻ u : ℝ, Uc hG M F ((plainBeads 2 r, plainBeads 2 r'), u)) =
      ∫⁻ h, ∫⁻ r₂, ∫⁻ r₁, P291.mass .left (fun y => pal (E2b hG M F) ((h, plainBeads 2 r₂), y))
        (tl hG .right (plainBeads 2 r₁) + (rl .right h + tl hG .right (plainBeads 2 r₂))) ∂D1 ∂D1 ∂D3 := by
  unfold weldInt
  simp only [inner_pal hG M hF]
  have mE := measurable_E3 hG M hF
  have mH : Measurable fun q : ℝ × Cn => pal (E3 hG M F) ((q.1, ()), q.2) :=
    (measurable_pal mE).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine (disint_len hG .right mH).trans ((palm_len hG .right mE (inv_E3 hG M) ()).trans ?_)
  have k1 : Measurable fun q : RawChain HField × HField × RawChain HField => plainBeads 2 q.1 := (measurable_plainBeads 2).comp measurable_fst
  have k2 : Measurable fun q : RawChain HField × HField × RawChain HField => plainBeads 2 q.2.2 := (measurable_plainBeads 2).comp measurable_snd.snd
  have k3 : Measurable fun q : RawChain HField × HField × RawChain HField => q.2.1 := measurable_snd.fst
  have k4 : Measurable fun q : RawChain HField × HField × RawChain HField =>
      tl hG .right (plainBeads 2 q.1) + rl .right q.2.1 + tl hG .right (plainBeads 2 q.2.2) :=
    (((measurable_tl hG .right).comp k1).add ((measurable_rl .right).comp k3)).add ((measurable_tl hG .right).comp k2)
  have m3 : Measurable fun q : RawChain HField × HField × RawChain HField =>
      E3 hG M F ((tl hG .right (plainBeads 2 q.1) + rl .right q.2.1 + tl hG .right (plainBeads 2 q.2.2), ()), plainBeads 2 q.1, q.2.1, plainBeads 2 q.2.2) :=
    mE.comp ((k4.prodMk measurable_const).prodMk (k1.prodMk (k3.prodMk k2)))
  refine (swap₃ D1 D3 D1 m3).trans (lintegral_congr fun h => lintegral_congr fun r₂ => lintegral_congr fun r₁ => ?_)
  show P291.mass .left (fun y => pal (E2b hG M F) ((h, plainBeads 2 r₂), y)) _ = _
  rw [add_assoc]

/-- Chosen bead in the second list. -/
theorem second_palm (hG : Ok3 G) (M : ℝ) (hF : Measurable F) (y : HField × Cn) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ r₁, P291.mass .left (fun x => pal (E2b hG M F) (y, x)) (tl hG .right (plainBeads 2 r₁) + c) ∂D1 =
      ka .right * ∫⁻ r, ∫⁻ h', ∫⁻ r', ww (tl hG .left (plainBeads 2 r) + rl .left h' + tl hG .left (plainBeads 2 r') - c) *
        E2b hG M F (y, plainBeads 2 r, h', plainBeads 2 r') ∂D1 ∂D3 ∂D1 := by
  have mE := measurable_E2b hG M hF
  have mp : Measurable fun x => pal (E2b hG M F) (y, x) := (measurable_pal mE).comp (measurable_const.prodMk measurable_id)
  have mm := P291.measurable_mass .left mp
  rw [len_law hG .right (g := fun T => P291.mass .left (fun x => pal (E2b hG M F) (y, x)) (T + c)) (mm.comp (measurable_id.add_const c)), move_half hc]
  congr 1
  let E4 : (ℝ × Unit) × Cn × HField × Cn → ℝ≥0∞ := fun q => ww (q.1.1 - c) * E2b hG M F (y, q.2)
  have mE4 : Measurable E4 := by
    have k1 : Measurable fun q : (ℝ × Unit) × Cn × HField × Cn => ww (q.1.1 - c) := measurable_ww.comp (measurable_fst.fst.sub_const c)
    have k2 : Measurable fun q : (ℝ × Unit) × Cn × HField × Cn => E2b hG M F (y, q.2) := mE.comp (measurable_const.prodMk measurable_snd)
    exact k1.mul k2
  have dE4 : DInv E4 := fun _ A B a ha h => congrArg (fun v => _ * v) (inv_E2b hG M y A B a ha h)
  have mH : Measurable fun q : ℝ × Cn => pal E4 ((q.1, ()), q.2) :=
    (measurable_pal mE4).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioi fun T _ => ?_)
    ((disint_len hG .left mH).trans (palm_len hG .left mE4 dE4 ()))
  have e : (if c < T then ENNReal.ofReal ((T - c) ^ (-(1 / 2) : ℝ)) else 0) = ww (T - c) := by
    unfold ww
    by_cases h : c < T
    · rw [ite_eq_left h, ite_eq_left (sub_pos.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (sub_pos.1 h')]
  show (if c < T then ENNReal.ofReal ((T - c) ^ (-(1 / 2) : ℝ)) else 0) * _ = _
  rw [e]
  unfold P291.mass
  have mp' : Measurable fun r : RawChain HField => (fun x => pal (E2b hG M F) (y, x)) (plainBeads 2 r) := mp.comp (measurable_plainBeads 2)
  rw [← lintegral_const_mul _ mp']
  exact lintegral_congr fun r => pal_mul (ww (T - c)) (E2b hG M F) y (plainBeads 2 r)

theorem Fv_mul (hG : Ok3 G) (g : ℝ → ℝ≥0∞) (h : HField) (x y : Cn) : Fv hG F h x y * g (tt hG h x y) = Fv hG (fun q => F q * g q.1) h x y := by
  unfold Fv
  split_ifs
  exacts [rfl, zero_mul _]

theorem measurable_ac_body (hG : Ok3 G) (M : ℝ) : Measurable fun q : (ℝ × RawChain HField) × HField =>
    ww (tl hG .left (plainBeads 2 q.1.2) + rl .left q.2 - q.1.1) * ll M (tl hG .right (plainBeads 2 q.1.2), rl .right q.2, q.1.1) := by
  have a1 : Measurable fun q : (ℝ × RawChain HField) × HField => plainBeads 2 q.1.2 := (measurable_plainBeads 2).comp measurable_fst.snd
  have a2 : Measurable fun q : (ℝ × RawChain HField) × HField => tl hG .left (plainBeads 2 q.1.2) + rl .left q.2 - q.1.1 :=
    (((measurable_tl hG .left).comp a1).add ((measurable_rl .left).comp measurable_snd)).sub measurable_fst.fst
  have a3 : Measurable fun q : (ℝ × RawChain HField) × HField => (tl hG .right (plainBeads 2 q.1.2), rl .right q.2, q.1.1) :=
    ((measurable_tl hG .right).comp a1).prodMk (((measurable_rl .right).comp measurable_snd).prodMk measurable_fst.fst)
  exact (measurable_ww.comp a2).mul ((measurable_ll M).comp a3)

theorem body_two (hG : Ok3 G) (M t : ℝ) : Measurable fun q : RawChain HField × HField =>
    ww (tl hG .left (plainBeads 2 q.1) + rl .left q.2 - t) * ll M (tl hG .right (plainBeads 2 q.1), rl .right q.2, t) := by
  have a1 : Measurable fun q : RawChain HField × HField => plainBeads 2 q.1 := (measurable_plainBeads 2).comp measurable_fst
  have a2 : Measurable fun q : RawChain HField × HField => tl hG .left (plainBeads 2 q.1) + rl .left q.2 - t :=
    (((measurable_tl hG .left).comp a1).add ((measurable_rl .left).comp measurable_snd)).sub_const _
  have a3 : Measurable fun q : RawChain HField × HField => (tl hG .right (plainBeads 2 q.1), rl .right q.2, t) :=
    ((measurable_tl hG .right).comp a1).prodMk (((measurable_rl .right).comp measurable_snd).prodMk measurable_const)
  exact (measurable_ww.comp a2).mul ((measurable_ll M).comp a3)

theorem body_one (hG : Ok3 G) (M t a b : ℝ) : Measurable fun h' : HField => ww (a + rl .left h' - t) * ll M (b, rl .right h', t) := by
  have a2 : Measurable fun h' : HField => a + rl .left h' - t := ((measurable_rl .left).const_add a).sub_const _
  have a3 : Measurable fun h' : HField => (b, rl .right h', t) := measurable_const.prodMk ((measurable_rl .right).prodMk measurable_const)
  exact (measurable_ww.comp a2).mul ((measurable_ll M).comp a3)

theorem measurable_Ac (hG : Ok3 G) (M : ℝ) : Measurable (Ac hG M) :=
  Measurable.lintegral_prod_right' (f := fun p : ℝ × RawChain HField => ∫⁻ h, ww (tl hG .left (plainBeads 2 p.2) + rl .left h - p.1) *
    ll M (tl hG .right (plainBeads 2 p.2), rl .right h, p.1) ∂D3) (measurable_ac_body hG M).lintegral_prod_right'

theorem key_in (hG : Ok3 G) (M : ℝ) (h : HField) (r₂ r' : RawChain HField) :
    ∫⁻ r, ∫⁻ h', ww (tl hG .left (plainBeads 2 r) + rl .left h' + tl hG .left (plainBeads 2 r') - (rl .right h + tl hG .right (plainBeads 2 r₂))) *
      E2b hG M F ((h, plainBeads 2 r₂), plainBeads 2 r, h', plainBeads 2 r') ∂D3 ∂D1 =
    Fv hG (fun q => F q * Ac hG M q.1) h (plainBeads 2 r₂) (plainBeads 2 r') := by
  rw [← Fv_mul hG (F := F) (Ac hG M)]
  set t := tt hG h (plainBeads 2 r₂) (plainBeads 2 r') with ht
  have m1 := body_two hG M t
  unfold Ac
  rw [← lintegral_const_mul _ m1.lintegral_prod_right']
  refine lintegral_congr fun r => ?_
  have m2 := body_one hG M t (tl hG .left (plainBeads 2 r)) (tl hG .right (plainBeads 2 r))
  refine Eq.trans ?_ (lintegral_const_mul _ m2)
  refine lintegral_congr_ae (hG.three.mono fun h' hh' => ?_)
  have e : tl hG .left (plainBeads 2 r) + rl .left h' + tl hG .left (plainBeads 2 r') - (rl .right h + tl hG .right (plainBeads 2 r₂)) =
      tl hG .left (plainBeads 2 r) + rl .left h' - t := by rw [ht]; unfold tt; ring
  show _ * E2b hG M F ((h, plainBeads 2 r₂), plainBeads 2 r, h', plainBeads 2 r') = _
  rw [e]
  unfold E2b
  rw [ite_eq_left hh']
  exact mul_left_comm _ _ _

theorem key (hG : Ok3 G) (M : ℝ) (hF : Measurable F) (h : HField) (r₂ : RawChain HField) :
    ∫⁻ r₁, P291.mass .left (fun y => pal (E2b hG M F) ((h, plainBeads 2 r₂), y))
        (tl hG .right (plainBeads 2 r₁) + (rl .right h + tl hG .right (plainBeads 2 r₂))) ∂D1 =
      ka .right * ∫⁻ r', Fv hG (fun q => F q * Ac hG M q.1) h (plainBeads 2 r₂) (plainBeads 2 r') ∂D1 := by
  have hc : 0 ≤ rl .right h + tl hG .right (plainBeads 2 r₂) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have mE := measurable_E2b hG M hF
  rw [second_palm hG M hF (h, plainBeads 2 r₂) hc]
  congr 1
  have a1 : Measurable fun q : RawChain HField × HField × RawChain HField => plainBeads 2 q.1 := (measurable_plainBeads 2).comp measurable_fst
  have a2 : Measurable fun q : RawChain HField × HField × RawChain HField => plainBeads 2 q.2.2 := (measurable_plainBeads 2).comp measurable_snd.snd
  have a3 : Measurable fun q : RawChain HField × HField × RawChain HField => q.2.1 := measurable_snd.fst
  have a4 : Measurable fun q : RawChain HField × HField × RawChain HField => tl hG .left (plainBeads 2 q.1) + rl .left q.2.1 +
      tl hG .left (plainBeads 2 q.2.2) - (rl .right h + tl hG .right (plainBeads 2 r₂)) :=
    ((((measurable_tl hG .left).comp a1).add ((measurable_rl .left).comp a3)).add ((measurable_tl hG .left).comp a2)).sub_const _
  have a5 : Measurable fun q : RawChain HField × HField × RawChain HField =>
      E2b hG M F ((h, plainBeads 2 r₂), plainBeads 2 q.1, q.2.1, plainBeads 2 q.2.2) := mE.comp (measurable_const.prodMk (a1.prodMk (a3.prodMk a2)))
  have a6 := (measurable_ww.comp a4).mul a5
  have a7 : Measurable fun q : HField × RawChain HField × RawChain HField => (q.2.2, q.1, q.2.1) :=
    measurable_snd.snd.prodMk (measurable_fst.prodMk measurable_snd.fst)
  refine (swap₃ D1 D3 D1 a6).trans ((swap₃ D3 D1 D1 (a6.comp a7)).trans (lintegral_congr fun r' => ?_))
  exact key_in hG M h r₂ r'

/-- **Second side.** -/
theorem c_side (hG : Ok3 G) (M : ℝ) (hF : Measurable F) :
    weldInt (chainBy 2 1 .right) (chainBy 2 1 .left) (fun r r' => ∫⁻ u : ℝ, Uc hG M F ((plainBeads 2 r, plainBeads 2 r'), u)) =
      ka .right * ∫⁻ h, ∫⁻ r, ∫⁻ r', Fv hG (fun q => F q * Ac hG M q.1) h (plainBeads 2 r) (plainBeads 2 r') ∂D1 ∂D1 ∂D3 := by
  rw [first_palm hG M hF]
  simp only [key hG M hF]
  have b1 : Measurable fun q : (HField × RawChain HField) × RawChain HField =>
      Fv hG (fun q => F q * Ac hG M q.1) q.1.1 (plainBeads 2 q.1.2) (plainBeads 2 q.2) :=
    mFv hG (hF.mul ((measurable_Ac hG M).comp measurable_fst)) measurable_fst.fst ((measurable_plainBeads 2).comp measurable_fst.snd)
      ((measurable_plainBeads 2).comp measurable_snd)
  rw [← lintegral_const_mul _ b1.lintegral_prod_right'.lintegral_prod_right']
  refine lintegral_congr fun h => ?_
  exact lintegral_const_mul _ (b1.lintegral_prod_right'.comp (measurable_const.prodMk measurable_id))

end CriticalFK.P432
