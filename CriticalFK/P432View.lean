import CriticalFK.P432Ae
import CriticalFK.P432One

/-! P432, part 28: measurability of the first side with its mark; the integral over the mark and the line. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.S41 (len bank chainLen afterBead beforeBead pointAt moveStart viewFrom viewLaw trunkLaw D2 D3)
open MoT.S16RB (mul)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

/-- `viewFrom` as a Borel map. -/
def vw (q : HField × ℝ) : HField :=
  chg 2 hWin (fun z : ℂ => ((-1 : ℝ) : ℂ) * (1 + z⁻¹)) (chg 2 hWin (mulChart (Real.exp (Real.log (-pointAt 2 .left q.2 q.1)) : ℝ)) q.1)

theorem measurable_vw : Measurable vw := by
  have m1 : Measurable fun q : HField × ℝ => (q.1, Real.log (-pointAt 2 .left q.2 q.1)) :=
    measurable_fst.prodMk (Real.measurable_log.comp (P430.measurable_pointAt .left).neg)
  have m2 : Measurable fun q : HField × ℝ => chg 2 hWin (mulChart (Real.exp (Real.log (-pointAt 2 .left q.2 q.1)) : ℝ)) q.1 :=
    Measurable.comp (g := fun x : HField × ℝ => chg 2 hWin (mulChart (Real.exp x.2 : ℝ)) x.1)
      (f := fun q : HField × ℝ => (q.1, Real.log (-pointAt 2 .left q.2 q.1))) (S13K.measurable_dil 2) m1
  have m3 : Measurable (chg 2 hWin (U := hWin) (fun z : ℂ => ((-1 : ℝ) : ℂ) * (1 + z⁻¹))) := measurable_chg 2 (conf_view (by norm_num : (-1 : ℝ) < 0))
  exact Measurable.comp (g := chg 2 hWin (U := hWin) (fun z : ℂ => ((-1 : ℝ) : ℂ) * (1 + z⁻¹)))
    (f := fun q : HField × ℝ => chg 2 hWin (mulChart (Real.exp (Real.log (-pointAt 2 .left q.2 q.1)) : ℝ)) q.1) m3 m2

theorem vw_eq {h : HField} {b : ℝ} (hb : pointAt 2 .left b h < 0) : viewFrom 2 b h = vw (h, b) := by
  unfold vw viewFrom
  dsimp only
  have h1 : 0 < -pointAt 2 .left b h := by linarith
  rw [Real.exp_log h1, chg_comp 2 (P430.conf_dil h1) (conf_view (by norm_num : (-1 : ℝ) < 0))]
  refine congrFun (congrArg _ (funext fun z => ?_)) h
  show _ = ((-pointAt 2 .left b h : ℝ) : ℂ) * (((-1 : ℝ) : ℂ) * (1 + z⁻¹))
  push_cast; ring

variable {F : ℝ × Cn × Cn → ℝ≥0∞} {S : HField × Curve → Cn × Cn}

theorem measurable_Eb (hG : Ok3 G) (M : ℝ) (hF : Measurable F) (mS : Measurable S) : Measurable (Eb hG M F S) := by
  let Q := ((ℝ × ℝ) × Curve) × Cn × HField × Cn
  have a1 : Measurable fun q : Q => q.2.2.1 := measurable_snd.snd.fst
  have a2 : Measurable fun q : Q => q.1.1.1 := measurable_fst.fst.fst
  have a3 : Measurable fun q : Q => q.1.1.2 := measurable_fst.fst.snd
  have a4 : Measurable fun q : Q => tl hG .left q.2.1 := (measurable_tl hG .left).comp measurable_snd.fst
  have a5 : Measurable fun q : Q => rl .right q.2.2.1 := (measurable_rl .right).comp a1
  have a6 : Measurable fun q : Q => rl .left q.2.2.1 := (measurable_rl .left).comp a1
  have a7 : Measurable fun q : Q => vw (q.2.2.1, q.1.1.2 - tl hG .left q.2.1) := measurable_vw.comp (a1.prodMk (a3.sub a4))
  have a8 : Measurable fun q : Q => F (rl .right q.2.2.1, S (vw (q.2.2.1, q.1.1.2 - tl hG .left q.2.1), q.1.2)) :=
    hF.comp (a5.prodMk (mS.comp (a7.prodMk measurable_fst.snd)))
  have s1 : MeasurableSet {q : Q | q.2.2.1 ∈ G} := a1 hG.inv.meas
  have m := mite (mand s1 (mand (measurableSet_lt a2 (a5.const_mul M)) (mand (measurableSet_lt a4 a3) (measurableSet_lt a3 (a4.add a6))))) a8
  refine (congrArg Measurable (funext fun q => ?_)).mp m
  unfold Eb
  by_cases k : q.2.2.1 ∈ G ∧ q.1.1.1 < M * rl .right q.2.2.1 ∧ tl hG .left q.2.1 < q.1.1.2 ∧ q.1.1.2 < tl hG .left q.2.1 + rl .left q.2.2.1
  · refine (ite_eq_left k).trans (Eq.trans ?_ (ite_eq_left k).symm)
    rw [vw_eq (point_neg (hG.fin _ k.1 .left) (sub_pos.2 k.2.2.1) (by linarith [k.2.2.2]))]
  · exact (ite_eq_right k).trans (ite_eq_right k).symm

/-- The left side of `Q7_R` for one field. -/
def Ph (F : ℝ × Cn × Cn → ℝ≥0∞) (S : HField × Curve → Cn × Cn) (h : HField) : ℝ≥0∞ :=
  ∫⁻ b in Ioo 0 (rl .left h), ∫⁻ Z, F (rl .right h, S (vw (h, b), Z)) ∂viewLaw

theorem measurable_Ph (hF : Measurable F) (mS : Measurable S) : Measurable (Ph F S) := by
  have a1 : Measurable fun q : (HField × ℝ) × Curve => F (rl .right q.1.1, S (vw q.1, q.2)) :=
    hF.comp (((measurable_rl .right).comp measurable_fst.fst).prodMk (mS.comp ((measurable_vw.comp measurable_fst).prodMk measurable_snd)))
  have a2 : Measurable fun q : HField × ℝ => if 0 < q.2 ∧ q.2 < rl .left q.1 then ∫⁻ Z, F (rl .right q.1, S (vw q, Z)) ∂viewLaw else 0 :=
    mite (mand (measurableSet_lt measurable_const measurable_snd) (measurableSet_lt measurable_snd ((measurable_rl .left).comp measurable_fst))) a1.lintegral_prod_right'
  refine (congrArg Measurable (funext fun h => ?_)).mp (Measurable.lintegral_prod_right' (ν := volume) a2)
  unfold Ph
  rw [← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun b => ?_
  by_cases k : 0 < b ∧ b < rl .left h
  · rw [indicator_of_mem (show b ∈ Ioo 0 (rl .left h) from k)]; exact ite_eq_left k
  · rw [indicator_of_notMem (show b ∉ Ioo 0 (rl .left h) from k)]; exact ite_eq_right k

/-- The invariant version. -/
def PhG (G : Set HField) (F : ℝ × Cn × Cn → ℝ≥0∞) (S : HField × Curve → Cn × Cn) (h : HField) : ℝ≥0∞ := if h ∈ G then Ph F S h else 0

theorem measurable_PhG (hG : Ok3 G) (hF : Measurable F) (mS : Measurable S) : Measurable (PhG G F S) := mite (p := fun h => h ∈ G) hG.inv.meas (measurable_Ph hF mS)

theorem vw_dil (hG : Ok3 G) {h : HField} (hh : h ∈ G) {b : ℝ} (h0 : 0 < b) (h1 : b < rl .left h) {a : ℝ} (ha : 0 < a) :
    vw (chg 2 hWin (mulChart (a : ℂ)) h, b) = vw (h, b) := by
  have k := point_neg (hG.fin h hh .left) h0 h1
  have k' : pointAt 2 .left b (chg 2 hWin (mulChart (a : ℂ)) h) < 0 := by
    rw [pointAt_dil (hG.inv.nice h hh) .left b ha]; exact mul_neg_of_pos_of_neg (inv_pos.2 ha) k
  rw [← vw_eq k', ← vw_eq k, view_dil (hG.inv.nice h hh) k ha]

theorem PhG_dil (hG : Ok3 G) {a : ℝ} (ha : 0 < a) (h : HField) : PhG G F S (chg 2 hWin (mulChart (a : ℂ)) h) = PhG G F S h := by
  have h1 := hG.inv.dil a ha h
  unfold PhG
  by_cases hh : h ∈ G
  · rw [ite_eq_left (h1.2 hh), ite_eq_left hh]
    unfold Ph
    rw [rl_dil hG .left hh ha, rl_dil hG .right hh ha]
    exact setLIntegral_congr_fun measurableSet_Ioo fun b hb => by simp only [vw_dil hG hh hb.1 hb.2 ha]
  · rw [ite_eq_right fun k => hh (h1.1 k), ite_eq_right hh]

/-- The integral over the mark and the line. -/
theorem Eb_int (hG : Ok3 G) (M : ℝ) (hF : Measurable F) (mS : Measurable S) (x y : Cn) :
    ∫⁻ b : ℝ, ∫⁻ Z, pal (Eb hG M F S) (((tl hG .right y, b), Z), x) ∂viewLaw = UX hG M (PhG G F S) (x, y) := by
  have mE := measurable_Eb hG M hF mS
  have e1 : ∀ b : ℝ, ∫⁻ Z, pal (Eb hG M F S) (((tl hG .right y, b), Z), x) ∂viewLaw =
      pal (fun q : (ℝ × ℝ) × Cn × HField × Cn => ∫⁻ Z, Eb hG M F S ((q.1, Z), q.2) ∂viewLaw) ((tl hG .right y, b), x) := fun b => pal_int viewLaw mE _ x
  simp only [e1]
  refine (pal_int volume (measurable_inner viewLaw mE) (tl hG .right y) x).trans (pal_congr x fun q => ?_)
  obtain ⟨x₁, h, x₂⟩ := q
  show ∫⁻ b : ℝ, ∫⁻ Z, Eb hG M F S (((tl hG .right y, b), Z), x₁, h, x₂) ∂viewLaw = EX G M (PhG G F S) (tl hG .right y, x₁, h, x₂)
  unfold Eb EX
  dsimp only
  by_cases k : h ∈ G ∧ tl hG .right y < M * rl .right h
  · rw [ite_eq_left k]
    unfold PhG Ph
    rw [ite_eq_left k.1, ← lintegral_indicator measurableSet_Ioo]
    refine Eq.trans (lintegral_congr fun b => ?_) (lintegral_sub_right_eq_self (μ := volume)
      ((Ioo 0 (rl .left h)).indicator fun b => ∫⁻ Z, F (rl .right h, S (vw (h, b), Z)) ∂viewLaw) (tl hG .left x₁))
    by_cases k' : tl hG .left x₁ < b ∧ b < tl hG .left x₁ + rl .left h
    · rw [indicator_of_mem (show b - tl hG .left x₁ ∈ Ioo 0 (rl .left h) from ⟨sub_pos.2 k'.1, by linarith [k'.2]⟩)]
      refine lintegral_congr fun Z => ?_
      rw [ite_eq_left ⟨k.1, k.2, k'⟩, vw_eq (point_neg (hG.fin _ k.1 .left) (sub_pos.2 k'.1) (by linarith [k'.2]))]
    · rw [indicator_of_notMem fun (h' : b - tl hG .left x₁ ∈ Ioo 0 (rl .left h)) => k' ⟨sub_pos.1 h'.1, by linarith [h'.2]⟩]
      refine (lintegral_congr fun Z => ?_).trans lintegral_zero
      exact ite_eq_right fun h' => k' h'.2.2
  · rw [ite_eq_right k]
    refine (lintegral_congr fun b => (lintegral_congr fun Z => ?_).trans lintegral_zero).trans lintegral_zero
    exact ite_eq_right fun h' => k ⟨h'.1, h'.2.1⟩

/-- Dilations of the field are not seen after the integral over the trunk. -/
theorem trunk_int (hS : ∀ h c, Good c → S (h, c) = S41.Cut.sides 2 (h, c)) (mS : Measurable S) {f : Cn × Cn → ℝ≥0∞} (hf : Measurable f) {a : ℝ} (ha : 0 < a)
    (k : HField) : ∫⁻ c, f (S (chg 2 hWin (mulChart (a : ℂ)) k, c)) ∂trunkLaw 2 = ∫⁻ c, f (S (k, c)) ∂trunkLaw 2 := by
  have m : Measurable fun c : Curve => c.map (dilation a) := N61_1.measurable_cmap (N61_1.continuous_dilation ha.ne')
  have e : (trunkLaw 2).map (fun c => c.map (dilation a)) = trunkLaw 2 := by
    rw [P291.trunk_two]; exact S16C2.law_dil (by norm_num) ha
  have mg : Measurable fun c : Curve => f (S (k, c)) := hf.comp (mS.comp (measurable_const.prodMk measurable_id))
  conv_rhs => rw [← e, lintegral_map mg m]
  refine lintegral_congr_ae ?_
  filter_upwards [trunk_shape, trunk_dil ha trunk_good] with c k1 k2
  have k0 : Good c := ⟨k1.1, k1.2.1⟩
  show f (S _) = f (S (k, c.map (mul (a : ℂ))))
  rw [hS _ _ k0, hS _ _ k2, dil_sides ha k k0 k2 (k1.2.2.2.2 _).1]

end CriticalFK.P432
