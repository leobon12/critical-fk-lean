import CriticalFK.P131Mark
import CriticalFK.P131Arc
import CriticalFK.P88Fields
import CriticalFK.S04Statements5
import CriticalFK.S06StatementsImages

/-! P131: the arcs at a length-typical point, for one sample of the second mark. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

theorem dil_neg_mv (t : ℝ) (h : HField) (a b : ℝ) :
    dil γ (-t) (mv γ h a b) = chg γ hWin (psi a b (Real.exp (-t))) h := by
  unfold dil S06P9.dl mv
  rw [chg_comp γ (S33P1.conf_mark a b) (conf_mul_half (Real.exp_pos _))]; rfl

/-- The field of the strip in the centered chart. -/
theorem strip_cent (a b : ℝ) {l : ℝ} (hl : 0 < l) (h : StripField) :
    toStrip γ (chg γ hWin (psi a b l) (ofStrip γ h)) = chg γ quantumStrip (stripPsi a b l) h := by
  unfold toStrip ofStrip
  have c := (confOnto_psi a b hl).conf
  rw [chg_comp γ S06P9.conf_log c, chg_comp γ (S06P9.conf_log.comp c) S06P9.conf_exp]; rfl

/-- The field of the disk in the centered chart is its image under the automorphism. -/
theorem disk_cent (a b : ℝ) {l : ℝ} (hl : 0 < l) (h : HField) :
    chg γ dWin uncayley (chg γ hWin (psi a b l) h) = autField γ (aut a b hl) (chg γ dWin uncayley h) := by
  have c := (confOnto_psi a b hl).conf
  unfold autField
  rw [chg_comp γ c P101.conf_uncayley, chg_comp γ P101.conf_uncayley (P88.conf_aut _)]
  refine S03S2.chg_congr' γ (fun w hw => ?_) h
  have hz : 0 < (uncayley w).im := P101.conf_uncayley.maps hw
  have hw' : S04.cayley (uncayley w) = w := P101.conf_uncayley.inj (by exact conf_cayley.maps hz) hw (P101.uncayley_cayley hz.le)
  have hu : (l : ℂ) * uncayley w + (((b - a)⁻¹ : ℝ) : ℂ) ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at this
    exact (mul_pos hl hz).ne' this
  have h1 := aut_cayley a b hl hz.le hu
  rw [hw'] at h1
  show psi a b l (uncayley w) = uncayley (autMap (aut a b hl) w)
  rw [h1, P101.uncayley_cayley (c.maps hz).le]

theorem disk_back (h : HField) : chg γ hWin S04.cayley (chg γ dWin uncayley h) = h := by
  rw [chg_comp γ P101.conf_uncayley conf_cayley]
  exact (S03S2.chg_congr' γ (fun z (hz : z ∈ points hWin) => P101.uncayley_cayley (le_of_lt (show 0 < z.im from hz))) h).trans (chg_id γ h)

/-- The intrinsic boundary measure of a disk is the length of the half plane. -/
theorem chart_len (h : HField) : diskChartBoundary γ (chg γ dWin uncayley h) = (halfLength γ h).map fun x : ℝ => S04.cayley x := by
  unfold diskChartBoundary; rw [disk_back]

theorem arc_ball {ν : Measure ℂ} {δ : ℝ} {A : Set ℂ} (h : ShortArc ν δ A) : A ⊆ Metric.closedBall 0 1 := by
  obtain ⟨⟨b, -, t, -, rfl⟩, -⟩ := h
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  rw [mem_closedBall_zero_iff]; exact le_of_eq hz.1

theorem turn_self {x : ℂ} (hx : x ∈ boundaryCircle) : turn x x = 0 := by
  have h := turn_circleFrom hx (u := 0) ⟨le_rfl, one_pos⟩
  rwa [circleFrom_zero] at h

/-- The scale of the centered chart. -/
def lam (Φ : HField → ℝ × HField) (γ s : ℝ) (q : RootedState × ℂ) : ℝ := Real.exp (-(cent Φ γ s q).1)

theorem measurable_cent {Φ : HField → ℝ × HField} (mΦ : Measurable Φ) (γ s : ℝ) : Measurable (cent Φ γ s) :=
  mΦ.comp ((S04C3.meas_shift measurable_id measurable_const).comp (measurable_marked γ))

/-- **One good second mark.** -/
theorem two_bound (h6 : U4_6_pullback_repaired) (h43 : S04.U4_3_intrinsic_version) (D : Data γ s)
    (hγ : γ ∈ Ioc gamma0 2) {θ : ℝ} (hθ : 0 < θ) {K : StripField → ℝ≥0∞}
    (acc : ∀ᵐ h ∂fieldLaw γ s, ∀ T > K (unitField γ s h), AccessBoundLocal γ θ s h (stripLength γ h) T)
    {Φ : HField → ℝ × HField} (mΦ : Measurable Φ)
    (hΦ : (twoLaw γ s).map (fun q => IGBlueprint.shift (cent Φ γ s q).2 (lev γ s)) = diskHalfLaw γ s ∧
      ∀ᵐ q ∂twoLaw γ s, marked γ q = dil γ (cent Φ γ s q).1 (IGBlueprint.shift (cent Φ γ s q).2 (lev γ s))) :
    ∀ᵐ q ∂twoLaw γ s, ∀ δ > 0, lengthTurn q.1.1.2.2 q.1.2 q.2 ∈ Ioo δ (1 - δ) → ∀ A : Set ℂ,
      IncidentArc q.1.1.2.2 q.1.2 δ A → ImageBound γ q.1.1.1 A
        (K (toStrip γ (cent Φ γ s q).2) * (ENNReal.ofReal (s ^ S06.beta γ) * ENNReal.ofReal δ ^ alpha γ θ)) := by
  have hP := D.two
  let k : RootedState × ℂ → HField := fun q => IGBlueprint.shift (cent Φ γ s q).2 (lev γ s)
  have mk : Measurable k := S04C3.meas_shift (measurable_cent mΦ γ s).snd measurable_const
  have hl : ∀ q, 0 < lam Φ γ s q := fun q => Real.exp_pos _
  have ek : ∀ᵐ q ∂twoLaw γ s, k q = chg γ hWin (psi (co q.2) (co q.1.2) (lam Φ γ s q)) (ofStrip γ q.1.1.1) := by
    filter_upwards [hΦ.2] with q hq
    rw [lam, ← dil_neg_mv]
    show k q = dil γ _ (marked γ q)
    rw [hq, dil_dil, neg_add_cancel, dil_zero]
  have L1 : (twoLaw γ s).map (fun q => q.1.1.1) = fieldLaw γ s := by
    rw [← D.fst, ← D.root_fst, ← D.two_fst, Measure.map_map measurable_fst measurable_fst,
      Measure.map_map (measurable_fst.comp measurable_fst) measurable_fst]; rfl
  have L2 : (twoLaw γ s).map (fun q => toStrip γ (k q)) = fieldLaw γ s := by
    rw [D.strip, ← hΦ.1, Measure.map_map (measurable_toStrip γ) mk]; rfl
  have mΨ : ∀ z, Measurable fun q : RootedState × ℂ => stripPsi (co q.2) (co q.1.2) (lam Φ γ s q) z := fun z => by
    have ma : Measurable fun q : RootedState × ℂ => co q.2 := measurable_co.comp measurable_snd
    have mb : Measurable fun q : RootedState × ℂ => co q.1.2 := measurable_co.comp measurable_fst.snd
    have ml : Measurable (lam Φ γ s) := Real.measurable_exp.comp (measurable_cent mΦ γ s).fst.neg
    unfold stripPsi
    simp_rw [psi_eq]
    exact Complex.measurable_log.comp ((Complex.measurable_ofReal.comp mb).sub
      ((((Complex.measurable_ofReal.comp ml).mul_const _).add (Complex.measurable_ofReal.comp (mb.sub ma).inv)).inv))
  have hp := pull h6 (P := twoLaw γ s) (γ := γ) (h := fun q => q.1.1.1) (g := fun q => toStrip γ (k q)) measurable_fst.fst.fst
    ((measurable_toStrip γ).comp mk) (L1 ▸ D.stripLoc) (L2 ▸ D.stripLoc)
    (Ψ := fun q => stripPsi (co q.2) (co q.1.2) (lam Φ γ s q)) (Eventually.of_forall fun q => confOnto_stripPsi _ _ (hl q)) mΨ
    (ek.mono fun q hq => by rw [hq, strip_cent _ _ (hl q)])
  have acc' : ∀ᵐ q ∂twoLaw γ s, ∀ T > K (unitField γ s (toStrip γ (k q))),
      AccessBoundLocal γ θ s (toStrip γ (k q)) (stripLength γ (toStrip γ (k q))) T :=
    ae_of_ae_map ((measurable_toStrip γ).comp mk).aemeasurable (L2.symm ▸ acc)
  obtain ⟨-, -, hin, hact⟩ := h43.2.2 γ D.sub
  have hin' := ae_of_ae_map (measurable_chg γ P101.conf_uncayley).aemeasurable (hin s D.s_pos)
  have i1 : ∀ᵐ q ∂twoLaw γ s, chg γ dWin uncayley (k q) ∈ intrinsicGood γ ∧ intrinsicDiskBoundary γ (chg γ dWin uncayley (k q)) =
      diskChartBoundary γ (chg γ dWin uncayley (k q)) := ae_of_ae_map mk.aemeasurable (hΦ.1.symm ▸ hin')
  have L3 : (twoLaw γ s).map (fun q => ofStrip γ q.1.1.1) = diskHalfLaw γ s := by
    rw [D.half, ← L1, Measure.map_map (measurable_ofStrip γ) measurable_fst.fst.fst]; rfl
  have mo : Measurable fun q : RootedState × ℂ => ofStrip γ q.1.1.1 := (measurable_ofStrip γ).comp measurable_fst.fst.fst
  have i2 : ∀ᵐ q ∂twoLaw γ s, chg γ dWin uncayley (ofStrip γ q.1.1.1) ∈ intrinsicGood γ ∧
      intrinsicDiskBoundary γ (chg γ dWin uncayley (ofStrip γ q.1.1.1)) = diskChartBoundary γ (chg γ dWin uncayley (ofStrip γ q.1.1.1)) :=
    ae_of_ae_map mo.aemeasurable (L3.symm ▸ hin')
  have i3 := ae_of_ae_map mo.aemeasurable (L3.symm ▸ D.halfCircle)
  filter_upwards [hp, acc', i1, i2, i3, ek, D.nice] with q h1 h2 h3 h4 h5 h7 hN δ hδ hgood A hA
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hN
  set a := co q.2 with ha
  set b := co q.1.2 with hb
  set l := lam Φ γ s q with hld
  have hl0 : 0 < l := hl q
  -- the boundary measure of the centered disk
  have eν : (q.1.1.2.2 : Measure ℂ) = (halfLength γ (ofStrip γ q.1.1.1)).map fun x : ℝ => S04.cayley x := by
    have e1 : (q.1.1.2.2 : Measure ℂ) = (halfLength γ (ofStrip γ q.1.1.1)).map bd := by
      rw [n2, ← h5.2, S06P9.toStrip_ofStrip]
    rw [e1]
    exact Measure.map_congr ((half_zero h5.1).mono fun x hx => bd_ne hx)
  have hM : (halfLength γ (k q)).map (fun x : ℝ => S04.cayley x) = (q.1.1.2.2 : Measure ℂ).map (autInv (aut a b hl0)) := by
    rw [← chart_len, ← h3.2, h7, disk_cent a b hl0, (hact _ h4.1 _).2, h4.2, chart_len, eν]
  have hab : a ≠ b := fun e => by
    have : q.2 = q.1.2 := by rw [← n5, ← n6, e]
    rw [this, lengthTurn, turn_self n3, arc_zero, measure_empty] at hgood
    simp at hgood; linarith [hgood.1]
  have hst : stripLength γ (toStrip γ (k q)) = (halfLength γ (k q)).map stripBoundary := by
    rw [stripLength_eq]
    show (halfLength γ (ofStrip γ (toStrip γ (k q)))).map stripBoundary = _
    rw [S06P9.ofStrip_toStrip]
  have hu : unitField γ s (toStrip γ (k q)) = toStrip γ (cent Φ γ s q).2 := by
    show IGBlueprint.shift _ (-lev γ s) = _
    rw [← toStrip_shift, shift_neg'']
  rw [hu] at h2
  obtain ⟨c, h1⟩ := h1 (autMap (aut a b hl0)) fun z hz => aut_strip a b hl0 hz
  have hb0 := Real.rpow_pos_of_pos D.s_pos (S06.beta γ)
  have hα : 0 ≤ alpha γ θ := mul_nonneg hθ.le (beta_pos D.pos).le
  have hδ' := ENNReal.ofReal_pos.2 hδ
  refine imageBound_scale (arc_ball hA.1) (mul_ne_zero (ENNReal.ofReal_pos.2 hb0).ne' (ENNReal.rpow_pos hδ' ENNReal.ofReal_ne_top).ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)) fun T hT => ?_
  rw [← mul_assoc]
  refine image_bound hγ hα (h2 T hT) (aut_continuous _) (aut_maps _) c h1 (arc_ball hA.1) fun y hy ε hε => ?_
  rw [hst]
  rw [← n5] at hgood hA
  rw [← n6] at hgood
  exact incident_tail hl0 D.s_pos n1 hab hM hδ.le hgood hA hy hε

end CriticalFK.P131
