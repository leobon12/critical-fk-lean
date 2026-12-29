import CriticalFK.P125Pair
import CriticalFK.P96Pin
import CriticalFK.P125Tilt
import LQGMetric.Papers.GM.S1.Dilate
import LQGMetric.Papers.GM.S1.WeakStrong
import SmallGammaGeodesics.CC.Prop21
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! P125. The local proxy of the pinned half-plane field near the real point `x`, read in the unit chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric LQGMetric.MetricGeometry IGBlueprint MoT MoT.S03F1
open scoped ENNReal Classical

namespace CriticalFK.P125

/-- An almost sure property of the first coordinate of a coupling is almost sure for the marginal;
no measurability of the property is needed. -/
lemma ae_first {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {q : Measure (X × Y)} [IsProbabilityMeasure q] {R : X → Prop} (h : ∀ᵐ ω ∂q, R ω.1) : ∀ᵐ x ∂q.map Prod.fst, R x := by
  have e : q.fst ⊗ₘ q.condKernel = q := q.disintegrate q.condKernel
  rw [← e] at h
  have h1 := Measure.ae_ae_of_ae_compProd h
  filter_upwards [h1] with x hx
  exact hx.exists.choose_spec

/-- The affine image of a window. -/
def affW (ρ x : ℝ) (hρ : 0 < ρ) (V : Window) : Window := ⟨aff ρ x '' V, by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  exact ((Homeomorph.mulLeft₀ (ρ : ℂ) hρ').trans (Homeomorph.addRight (x : ℂ))).isOpenMap _ V.isOpen⟩

lemma affW_half {ρ x : ℝ} (hρ : 0 < ρ) {V : Window} (hV : V ≤ hWin) : affW ρ x hρ V ≤ hWin := by
  rintro _ ⟨u, hu, rfl⟩
  have h : 0 < u.im := hV hu
  show 0 < ((ρ : ℂ) * u + x).im
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  positivity

/-- The factor between the pinned field and the field normalized in the disk `(x, ρ)`. -/
def fac (ρ x : ℝ) (h : PlaneField) : ℝ :=
  ρ ^ (S06.xi0 * S06.Q0) * Real.exp (S06.xi0 * (√2 * inc ρ x 4 0 h))

lemma fac_pos {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) (h : PlaneField) : 0 < fac ρ x h :=
  mul_pos (Real.rpow_pos_of_pos hρ _) (Real.exp_pos _)

/-- **The chart.** Lengths of paths in the image of the fixed box are a random factor times the
lengths of a plane metric which on the box is the local proxy of the normalized field. -/
theorem chart (hD : S06.D4_6_proxy_repaired) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) : ∀ᵐ h ∂wp, ∃ d : ContMetric,
    (∀ p : S06.InteriorPath (points Vw),
      S06.length (S06.localProxy Vw (evenFld Vw (rec ρ x h))) p.1 0 1 = d.len p.1 0 1) ∧
    ∀ p : S06.InteriorPath (points Vw),
      S06.length (S06.localProxy hWin (restrictField hWin (P96.T4 h))) (fun t => aff ρ x (p.1 t)) 0 1 =
        ENNReal.ofReal (fac ρ x h) * d.len p.1 0 1 := by
  have hsb : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hη : IsNormalizedWPGFF (rec ρ x) wp := SmallGammaGeodesics.CC.isNormalizedWPGFF_lemma26 wp_norm.1 (x : ℂ) hρ
  obtain ⟨q, hq, q₁, hn, f, hf, -, hae⟩ := box_couple hD wp hη
  obtain ⟨⟨hs, -⟩, hγ, hξ, hQ, hξ0, -, -, hloc⟩ := hD
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  let V' := affW ρ x hρ Vw
  have hV' : V' ≤ hWin := affW_half hρ Vw_half
  let G : PlaneField × PlaneField → PlaneField := fun ω => ω.2 + ofCont (f ω)
  let c : PlaneField × PlaneField → ℝ := fun ω => √2 * (-circleAvg ω.1 4 0 - -circleAvg ω.1 ρ x)
  have hc : Measurable c := ((((measurable_circleAvg_left 4 0).comp measurable_fst).neg).sub
    ((measurable_circleAvg_left ρ x).comp measurable_fst).neg).const_mul _
  have hG : IsGFFPlusCont G q := gpc_cont hn.1 hf
  have hGc := gpc_const hG hc
  let H : PlaneField × PlaneField → PlaneField := fun ω => affineComp ρ⁻¹ (-((x : ℂ) / ρ)) (addConst (G ω) (c ω))
  have hH : IsGFFPlusCont H q := GM.isGFFPlusCont_affineComp hGc (inv_pos.2 hρ) _
  have hback : ∀ ω, affineComp ρ x (H ω) = addConst (G ω) (c ω) := fun ω => by
    show affineComp ρ x (affineComp ρ⁻¹ _ _) = _
    rw [GM.affineComp_comp hρ.ne' (inv_ne_zero hρ.ne'), inv_mul_cancel₀ hρ.ne']
    convert GM.affineComp_one_zero _ using 2
    push_cast; field_simp; ring
  have h1 := (hloc.1 V').2 q H hH
  have h2 := hs.coord q H hH ρ hρ x
  have h3 := hs.ae_dist_addConst hG
  have h4 : ∀ᵐ ω ∂q, ∀ p : S06.InteriorPath (points V'),
      S06.length (S06.localProxy hWin (restrictField hWin (P96.T4 ω.1))) p.1 0 1 =
        S06.length (S06.localProxy V' (restrictField V' (P96.T4 ω.1))) p.1 0 1 := by
    have hw : ∀ᵐ h ∂wp, ∀ p : S06.InteriorPath (points V'),
        S06.length (S06.localProxy hWin (restrictField hWin (P96.T4 h))) p.1 0 1 =
          S06.length (S06.localProxy V' (restrictField V' (P96.T4 h))) p.1 0 1 := by
      have ca : Measurable fun h : PlaneField => -circleAvg h 4 0 := (measurable_circleAvg_left 4 0).neg
      have h5 := hloc.2.2 hWin V' hV' _ (loc_even_shift (P := wp) (G := id) wp_norm.1 ca)
      have hm : AEMeasurable (fun h : PlaneField => evenFld hWin (shift (id h) (-circleAvg h 4 0))) wp := by
        have h7 : AEMeasurable (fun h : PlaneField => shift (id h) (-circleAvg h 4 0)) wp :=
          S03F1.aemeasurable_shift (U := ⊤) (h := id) aemeasurable_id ca.aemeasurable
        exact (measurable_evenFld (U := ⊤) (V := hWin) top_star le_top).comp_aemeasurable h7
      filter_upwards [ae_of_ae_map hm h5] with h h6 p
      have e : restrictField hWin (P96.T4 h) = evenFld hWin (shift (id h) (-circleAvg h 4 0)) := rest_even _ _
      rw [← rest_rest hV' (P96.T4 h), e]
      exact h6 p
    rw [← q₁] at hw
    exact ae_of_ae_map measurable_fst.aemeasurable hw
  have key : ∀ᵐ ω ∂q, ∃ d : ContMetric,
      (∀ p : S06.InteriorPath (points Vw),
        S06.length (S06.localProxy Vw (evenFld Vw (rec ρ x ω.1))) p.1 0 1 = d.len p.1 0 1) ∧
      ∀ p : S06.InteriorPath (points Vw),
        S06.length (S06.localProxy hWin (restrictField hWin (P96.T4 ω.1))) (fun t => aff ρ x (p.1 t)) 0 1 =
          ENNReal.ofReal (fac ρ x ω.1) * d.len p.1 0 1 := by
    filter_upwards [hae, h1, h2, h3, h4] with ω ⟨a0, a1, _⟩ a2 a3 a4 a5
    refine ⟨S06.proxy (G ω), a1, fun p => ?_⟩
    have cont : Continuous fun t => aff ρ x (p.1 t) := by
      unfold aff; exact (continuous_const.mul p.1.continuous).add continuous_const
    let p' : S06.InteriorPath (points V') := ⟨⟨_, cont⟩, fun t ht => ⟨_, p.2 t ht, rfl⟩⟩
    have e1 : restrictField V' (P96.T4 ω.1) = restrictTo V' (H ω) := by
      rw [← S03F2.restrictField_eq_restrictTo]
      exact field_id (h := ω.1) (g := G ω) hρ x rfl a0
    have e2 := (a5 p').trans ((length_congr (D' := (S06.proxy (H ω)).internal V')
      (fun u hu v hv => by rw [e1]; exact a2 u hu v hv) p'.2).trans (length_internal _ p'))
    refine e2.trans ?_
    have e3 : ∀ u v : ℂ, ext (S06.proxy (H ω)) (aff ρ x u) (aff ρ x v) =
        ENNReal.ofReal (fac ρ x ω.1) * ext (S06.proxy (G ω)) u v := fun u v => by
      unfold ext
      rw [← ENNReal.ofReal_mul (fac_pos hρ _ _).le]
      congr 1
      refine (a3 u v).trans ?_
      rw [hback, show addConst (addConst (G ω) (c ω)) (LQGMetric.Q S06.gamma0 * Real.log ρ) =
        addConst (G ω) (c ω + LQGMetric.Q S06.gamma0 * Real.log ρ) from DFunLike.ext _ _ fun φ => by
          rw [GFFInv.addConst_apply, GFFInv.addConst_apply, GFFInv.addConst_apply]; ring, a4, hξ, hQ]
      congr 1
      rw [fac, Real.rpow_def_of_pos hρ, ← Real.exp_add]
      congr 1
      simp only [c, inc]; ring
    rw [← length_ext, ← length_ext, ← length_mul]
    unfold S06.length
    exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ =>
      Finset.sum_congr rfl fun _ _ => e3 _ _
  have := ae_first (R := fun h => ∃ d : ContMetric,
      (∀ p : S06.InteriorPath (points Vw),
        S06.length (S06.localProxy Vw (evenFld Vw (rec ρ x h))) p.1 0 1 = d.len p.1 0 1) ∧
      ∀ p : S06.InteriorPath (points Vw),
        S06.length (S06.localProxy hWin (restrictField hWin (P96.T4 h))) (fun t => aff ρ x (p.1 t)) 0 1 =
          ENNReal.ofReal (fac ρ x h) * d.len p.1 0 1) key
  rwa [q₁] at this

end CriticalFK.P125
