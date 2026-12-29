import CriticalFK.P433Cpl

/-! P433, part W: the main term. With the field of the bead drawn from the independent lateral field, the integral over the heights is the
product of a weight and of the integral of the test over the beads without a tag. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S24N15A (farW mem_far far_le GoodMax unlin argF)
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- The test of a bead, seen from its opening mark. -/
def thB (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η : ℝ) (k : HField) : ℝ≥0∞ := obs χ G η 0 (Iio 0) k

theorem measurable_thB (mχ : Measurable χ) (mG : Measurable G) : Measurable (thB χ G η) := measurable_obs mχ mG _ measurableSet_Iio

/-- The height of the bead minus `M'`. -/
def Cpl.xi (c : Cpl) (η a : ℝ) (q : Om) : ℝ := c.D (c.O q) - 2 / η * Real.log (c.X η a q).toReal + (η - a - dDr η)

theorem Cpl.mxi (c : Cpl) : Measurable (c.xi η a) :=
  ((c.mD.comp c.mO).sub ((Real.measurable_log.comp c.mX.ennreal_toReal).const_mul _)).add_const _

/-- The place of the maximum. -/
def Cpl.L (_c : Cpl) (H : Hlf (dDr η)) (l x M' : ℝ) (b : TwoSided) : ℝ := argF (H.p (M' - 2 / η * Real.log (l * x), b))

theorem Cpl.mL (c : Cpl) (H : Hlf (dDr η)) (x : ℝ) : Measurable fun q : ℝ × TwoSided => c.L H l x q.1 q.2 :=
  S24N15A.measurable_argF.comp (H.mp.comp ((measurable_fst.sub_const _).prodMk measurable_snd))

/-- The bead with the independent lateral field. -/
def Cpl.kB (c : Cpl) (H : Hlf (dDr η)) (a l x M' : ℝ) (r : TwoSided × Om) : HField :=
  bd (dDr η) η (M' + c.xi η a r.2) r.1 (dil hWin (-c.L H l x M' r.1) (c.Y' r.2))

theorem measurable_bd (d : ℝ) : Measurable fun q : ℝ × TwoSided × HField => bd d η q.1 q.2.1 q.2.2 :=
  S04C3.meas_shift ((P283.measurable_hl d η).comp measurable_snd) measurable_fst

/-- The weight. -/
def Cpl.WW (c : Cpl) (η a : ℝ) : ℝ≥0∞ := ∫⁻ q, c.X η a q ^ (2 * a / η - 1) * ENNReal.ofReal (Real.exp (dDr η * c.xi η a q)) ∂P1

/-- The integral over the beads. -/
def II (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η : ℝ) : ℝ≥0∞ :=
  ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-(dDr η * m))) * ∫⁻ ω, thB χ G η (bd (dDr η) η m ω.1 ω.2) ∂twoSided.prod latL

/-- The length on the left is a function of the field off the disk. -/
theorem Cpl.X_out (c : Cpl) (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) : ∃ X₁ : Fld outW → ℝ≥0∞, Measurable X₁ ∧ ∀ᵐ q ∂P1, c.X η a q = X₁ (c.O q) := by
  have m1 : Measurable fun h : Fld farW => edgeLen η Jf h (Iio 0) :=
    (Measure.measurable_coe measurableSet_Iio).comp ((S03A2M.choice_borel η).2 farW Jf flat_far).1
  refine ⟨fun w => cL η * edgeLen η Jf (c.f w + regular farW (tagMean η a 1)) (Iio 0), ?_, ?_⟩
  · exact (m1.comp (S03S2.meas_add c.mf measurable_const)).const_mul _
  · have m4 : MeasurePreserving c.Gs P1 freeH := ⟨c.mGs, c.lawGs⟩
    filter_upwards [m4.quasiMeasurePreserving.ae (ae_Tg hη ha)] with q h
    have e : restrictField farW (tagFld η a 1 (c.Gs q) 0) = c.f (c.O q) + regular farW (tagMean η a 1) := by rw [tag_far, c.out]
    show lf η _ = _
    unfold lf
    rw [ln_lt hη, Measure.smul_apply, smul_eq_mul, ← e, (far_len (h 0).ok).1, Measure.restrict_apply measurableSet_Iio]
    congr 2
    refine (inter_eq_left.2 fun x hx => ?_).symm
    intro hx'
    have h1 : 1 ≤ |x - Real.exp 1| := left_out hx
    exact absurd h1 (not_le.2 (abs_lt.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩))

/-- Integrals over the rest, by independence. -/
theorem Cpl.ind_int (c : Cpl) {Ψ : HField × Fld outW → ℝ≥0∞} (mΨ : Measurable Ψ) {θ : HField → HField} (hθ : MeasurePreserving θ latL latL) :
    ∫⁻ q, Ψ (θ (c.Y' q), c.O q) ∂P1 = ∫⁻ w, ∫⁻ Y, Ψ (Y, w) ∂latL ∂P1.map c.O := by
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map c.mY'.aemeasurable c.mO.aemeasurable).1 c.ind
  have mO := c.mO
  have hPO : IsProbabilityMeasure (P1.map c.O) := (Measure.isProbabilityMeasure_map_iff mO.aemeasurable).2 inferInstance
  have m2 : Measurable fun p : HField × Fld outW => Ψ (θ p.1, p.2) := mΨ.comp ((hθ.measurable.comp measurable_fst).prodMk measurable_snd)
  calc ∫⁻ q, Ψ (θ (c.Y' q), c.O q) ∂P1 = ∫⁻ p, Ψ (θ p.1, p.2) ∂P1.map (fun q => (c.Y' q, c.O q)) := (lintegral_map m2 (c.mY'.prodMk mO)).symm
    _ = ∫⁻ w, ∫⁻ Y, Ψ (θ Y, w) ∂latL ∂P1.map c.O := by rw [h1, c.lawY', lintegral_prod_symm _ m2.aemeasurable]
    _ = _ := lintegral_congr fun w => hθ.lintegral_comp (mΨ.comp measurable_prodMk_right)

/-- The computation. -/
theorem abs_main {B Z V : Type} [MeasurableSpace B] [MeasurableSpace Z] [MeasurableSpace V] {β : Measure B} {ν : Measure Z} {κ : Measure V}
    [IsProbabilityMeasure β] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] {X₁ : V → ℝ≥0∞} (mX : Measurable X₁) {ξ : V → ℝ} (mξ : Measurable ξ)
    {T : ℝ × B × Z → ℝ≥0∞} (mT : Measurable T) (d : ℝ) :
    ∫⁻ M' : ℝ, ENNReal.ofReal (Real.exp (-(d * M'))) * ∫⁻ b, ∫⁻ w, ∫⁻ Y, X₁ w * T (M' + ξ w, b, Y) ∂ν ∂κ ∂β =
      (∫⁻ w, X₁ w * ENNReal.ofReal (Real.exp (d * ξ w)) ∂κ) * ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-(d * m))) * ∫⁻ ω, T (m, ω) ∂β.prod ν := by
  let J : ℝ → ℝ≥0∞ := fun m => ∫⁻ ω, T (m, ω) ∂β.prod ν
  have mJ : Measurable J := mT.lintegral_prod_right' (ν := β.prod ν)
  have me : ∀ s : ℝ, Measurable fun m : ℝ => ENNReal.ofReal (Real.exp (s * m)) := fun s => by fun_prop
  have e1 : ∀ M', ∫⁻ b, ∫⁻ w, ∫⁻ Y, X₁ w * T (M' + ξ w, b, Y) ∂ν ∂κ ∂β = ∫⁻ w, X₁ w * J (M' + ξ w) ∂κ := fun M' => by
    have m5 : Measurable fun p : (B × V) × Z => X₁ p.1.2 * T (M' + ξ p.1.2, p.1.1, p.2) :=
      (mX.comp measurable_fst.snd).mul (mT.comp (((mξ.comp measurable_fst.snd).const_add _).prodMk (measurable_fst.fst.prodMk measurable_snd)))
    rw [lintegral_lintegral_swap m5.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun w => ?_
    have m6 : Measurable fun p : B × Z => T (M' + ξ w, p) := mT.comp measurable_prodMk_left
    have m7 : ∀ b, Measurable fun Y => T (M' + ξ w, b, Y) := fun b => m6.comp measurable_prodMk_left
    calc _ = ∫⁻ b, X₁ w * ∫⁻ Y, T (M' + ξ w, b, Y) ∂ν ∂β := lintegral_congr fun b => lintegral_const_mul _ (m7 b)
      _ = X₁ w * ∫⁻ b, ∫⁻ Y, T (M' + ξ w, b, Y) ∂ν ∂β := lintegral_const_mul _ m6.lintegral_prod_right'
      _ = _ := congrArg _ (lintegral_prod _ m6.aemeasurable).symm
  simp only [e1]
  have m8 : Measurable fun p : ℝ × V => ENNReal.ofReal (Real.exp (-(d * p.1))) * (X₁ p.2 * J (p.1 + ξ p.2)) :=
    (by fun_prop : Measurable fun p : ℝ × V => ENNReal.ofReal (Real.exp (-(d * p.1)))).mul
      ((mX.comp measurable_snd).mul (mJ.comp (measurable_fst.add (mξ.comp measurable_snd))))
  calc _ = ∫⁻ w, (∫⁻ M' : ℝ, ENNReal.ofReal (Real.exp (-(d * M'))) * (X₁ w * J (M' + ξ w))) ∂κ := by
        rw [← lintegral_lintegral_swap m8.aemeasurable]
        exact lintegral_congr fun M' => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ w, (X₁ w * ENNReal.ofReal (Real.exp (d * ξ w)) * ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-(d * m))) * J m) ∂κ := by
        refine lintegral_congr fun w => ?_
        have m9 : Measurable fun m : ℝ => ENNReal.ofReal (Real.exp (-(d * m))) * J m := (by fun_prop : Measurable fun m : ℝ => ENNReal.ofReal (Real.exp (-(d * m)))).mul mJ
        have e2 : ∫⁻ m : ℝ, ENNReal.ofReal (Real.exp (-(d * m))) * J m = ∫⁻ M' : ℝ, ENNReal.ofReal (Real.exp (-(d * (M' + ξ w)))) * J (M' + ξ w) :=
          (lintegral_add_right_eq_self (μ := volume) (fun m : ℝ => ENNReal.ofReal (Real.exp (-(d * m))) * J m) (ξ w)).symm
        have m10 : Measurable fun M' : ℝ => ENNReal.ofReal (Real.exp (-(d * (M' + ξ w)))) * J (M' + ξ w) := m9.comp (measurable_id.add_const (ξ w))
        rw [e2, ← lintegral_const_mul _ m10]
        refine lintegral_congr fun M' => ?_
        have e3 : ENNReal.ofReal (Real.exp (-(d * M'))) = ENNReal.ofReal (Real.exp (d * ξ w)) * ENNReal.ofReal (Real.exp (-(d * (M' + ξ w)))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        rw [e3]; ring
    _ = _ := by
        have m10 : Measurable fun w => X₁ w * ENNReal.ofReal (Real.exp (d * ξ w)) := mX.mul (mξ.const_mul _).exp.ennreal_ofReal
        rw [lintegral_mul_const _ m10]

theorem meas_mk {T : Type} [MeasurableSpace T] {d : ℝ} {m : T → ℝ} (hm : Measurable m) {b : T → TwoSided} (hb : Measurable b) {Z : T → HField} (hZ : Measurable Z) :
    Measurable fun t => bd d η (m t) (b t) (Z t) :=
  S04C3.meas_shift ((P283.measurable_hl d η).comp (hb.prodMk hZ)) hm

theorem Cpl.mLb (c : Cpl) (H : Hlf (dDr η)) (x M' : ℝ) : Measurable fun b : TwoSided => c.L H l x M' b :=
  S24N15A.measurable_argF.comp (H.mp.comp measurable_prodMk_left)

theorem Cpl.mdil (c : Cpl) (H : Hlf (dDr η)) (x M' : ℝ) {Z : Om → HField} (hZ : Measurable Z) :
    Measurable fun r : TwoSided × Om => dil hWin (-c.L H l x M' r.1) (Z r.2) := by
  have m1 : Measurable fun r : TwoSided × Om => -c.L H l x M' r.1 := ((c.mLb H x M').comp measurable_fst).neg
  exact S24N15A.meas_dil m1 (hZ.comp measurable_snd)

theorem Cpl.mkB (c : Cpl) (H : Hlf (dDr η)) (x M' : ℝ) : Measurable (c.kB H a l x M') :=
  meas_mk ((c.mxi.comp measurable_snd).const_add _) measurable_fst (c.mdil H x M' c.mY')

/-- **The main term.** -/
theorem Cpl.main_int (c : Cpl) (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) (H : Hlf (dDr η)) (mχ : Measurable χ) (mG : Measurable G) (x : ℝ) :
    ∫⁻ M' : ℝ, ENNReal.ofReal (Real.exp (-(dDr η * M'))) * ∫⁻ r, c.X η a r.2 ^ (2 * a / η - 1) * thB χ G η (c.kB H a l x M' r) ∂QQ = c.WW η a * II χ G η := by
  obtain ⟨X₁, mX₁, hX⟩ := c.X_out hη ha
  let ξ : Fld outW → ℝ := fun w => c.D w - 2 / η * Real.log (X₁ w).toReal + (η - a - dDr η)
  have mξ : Measurable ξ := (c.mD.sub ((Real.measurable_log.comp mX₁.ennreal_toReal).const_mul _)).add_const _
  have hξ : ∀ᵐ q ∂P1, c.X η a q = X₁ (c.O q) ∧ c.xi η a q = ξ (c.O q) := hX.mono fun q h => ⟨h, by unfold Cpl.xi; rw [h]⟩
  have hPO : IsProbabilityMeasure (P1.map c.O) := (Measure.isProbabilityMeasure_map_iff c.mO.aemeasurable).2 inferInstance
  let T : ℝ × TwoSided × HField → ℝ≥0∞ := fun q => thB χ G η (bd (dDr η) η q.1 q.2.1 q.2.2)
  have mT : Measurable T := (measurable_thB mχ mG).comp (measurable_bd (dDr η))
  have m0 : Measurable fun w => X₁ w ^ (2 * a / η - 1) := mX₁.pow_const _
  have key := abs_main (β := twoSided) (ν := latL) (κ := P1.map c.O) m0 mξ mT (dDr η)
  have e0 : ∫⁻ w, X₁ w ^ (2 * a / η - 1) * ENNReal.ofReal (Real.exp (dDr η * ξ w)) ∂P1.map c.O = c.WW η a := by
    have m10 : Measurable fun w => X₁ w ^ (2 * a / η - 1) * ENNReal.ofReal (Real.exp (dDr η * ξ w)) := m0.mul (mξ.const_mul _).exp.ennreal_ofReal
    rw [lintegral_map m10 c.mO]
    exact lintegral_congr_ae (hξ.mono fun q h => by simp only [h.1, h.2])
  rw [e0] at key
  refine Eq.trans (lintegral_congr fun M' => congrArg _ ?_) key
  have m1 : Measurable fun r : TwoSided × Om => c.X η a r.2 ^ (2 * a / η - 1) * thB χ G η (c.kB H a l x M' r) :=
    ((c.mX.comp measurable_snd).pow_const _).mul ((measurable_thB mχ mG).comp (c.mkB H x M'))
  rw [lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun b => ?_
  have m3 : Measurable fun p : HField × Fld outW => X₁ p.2 ^ (2 * a / η - 1) * T (M' + ξ p.2, b, p.1) :=
    (m0.comp measurable_snd).mul (mT.comp (((mξ.comp measurable_snd).const_add _).prodMk (measurable_const.prodMk measurable_fst)))
  refine Eq.trans ?_ (c.ind_int m3 (dil_pres (-c.L H l x M' b)))
  refine lintegral_congr_ae (hξ.mono fun q h => ?_)
  show c.X η a q ^ _ * thB χ G η (bd (dDr η) η (M' + c.xi η a q) b _) = _
  rw [h.2, h.1]

end CriticalFK.P433
