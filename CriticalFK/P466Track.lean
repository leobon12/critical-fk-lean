import CriticalFK.P466Coord
import CriticalFK.P466Cov
import CriticalFK.P466Walk

/-! P466: **the trunks towards two targets agree until the arc between the targets is met**, almost surely, for random marks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
attribute [-instance] IGBlueprint.curveTopology
open S44
open P110 (Mo Mi)

/-- The trunk of the exploration from `x` to `y`, in the disk. -/
def tr (c : ℝ) (x y : ℂ) (J : Fld dWin) (u : ℝ≥0) : ℂ := Mo x (P101.mid x y) (trunkAt (chordField c x y J) u)

/-- The coordinate of `y'` in the chart towards `y`. -/
def co (x y y' : ℂ) : ℝ := (Mi x (P101.mid x y) y').re

section Marks
variable {x y y' : ℂ}

theorem co_eq (h : GoodMarks x y) (h' : GoodMarks x y') (hne : y ≠ y') : ((co x y y' : ℝ) : ℂ) = Mi x (P101.mid x y) y' :=
  Complex.ext rfl (by
    rw [Complex.ofReal_im]
    exact (mi_self h.1 (P101.mid_norm x y) h'.2.1 (by rw [P101.mid_sq h.1 h.2.1]; exact hne.symm)).symm)

theorem sq_diff (h : GoodMarks x y) (h' : GoodMarks x y') (hne : y ≠ y') : P101.mid x y ^ 2 - P101.mid x y' ^ 2 ≠ 0 := fun k => hne (by
  rw [← P101.mid_sq h.1 h.2.1, ← P101.mid_sq h'.1 h'.2.1, sub_eq_zero.1 k])

theorem co_sign (h : GoodMarks x y) (h' : GoodMarks x y') (hne : y ≠ y') : co x y y' * co x y' y < 0 :=
  change_sign h.1 (P101.mid_norm x y) (P101.mid_norm x y') (P101.mid_im h.1 h.2.1 h.2.2) (P101.mid_im h'.1 h'.2.1 h'.2.2) (sq_diff h h' hne)
    (by rw [co_eq h h' hne, P101.mid_sq h'.1 h'.2.1]) (by rw [co_eq h' h hne.symm, P101.mid_sq h.1 h.2.1])

theorem co_change (h : GoodMarks x y) (h' : GoodMarks x y') (hne : y ≠ y') {z : ℂ} (hz : 0 ≤ z.im) (he : z ≠ co x y y') :
    Mo x (P101.mid x y') (co x y' y * z / (z - co x y y')) = Mo x (P101.mid x y) z := by
  have hi := P101.mid_im h.1 h.2.1 h.2.2
  have hi' := P101.mid_im h'.1 h'.2.1 h'.2.2
  have e1 := co_eq h h' hne
  have e2 := co_eq h' h hne.symm
  rw [e1] at he
  have := (mo_change (P110.ne_zero_of_norm h.1) (P110.ne_zero_of_norm (P101.mid_norm x y)) (P110.ne_zero_of_norm (P101.mid_norm x y'))
    (P110.sq_ne hi (P101.mid_norm x y)) (P110.sq_ne hi' (P101.mid_norm x y')) (sq_diff h h' hne) (P110.mo_den hi hz)
    (by rw [P101.mid_sq h'.1 h'.2.1]; exact sub_ne_zero.2 he)).2
  rw [P101.mid_sq h'.1 h'.2.1, P101.mid_sq h.1 h.2.1] at this
  rw [e1, e2]; exact this

theorem psi_conf {ε : ℝ} (hε : ε ≠ 0) : DifferentiableOn ℂ (localCoord (targetMap ε)) (points hWin) ∧
    InjOn (localCoord (targetMap ε)) (points hWin) ∧ MapsTo (localCoord (targetMap ε)) (points hWin) (points hWin) := by
  have h0 : ∀ z ∈ points hWin, z ≠ -(ε : ℂ) := fun z hz h => by
    have h1 : 0 < z.im := hz
    rw [h] at h1; simp at h1
  have hv : ∀ z ∈ points hWin, localCoord (targetMap ε) z = ε * z / (ε + z) := fun z hz => N44_2Fin.psi_val (h0 z hz)
  refine ⟨?_, fun z hz w hw e => N44_2Fin.psi_inj hε (h0 z hz) (h0 w hw) e, fun z hz => N44_2Fin.psi_H hε hz⟩
  refine DifferentiableOn.congr (f := fun z : ℂ => ε * z / (ε + z)) ?_ hv
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun z hz h => h0 z hz ?_
  linear_combination h

/-- **The field seen from the other target.** -/
theorem field_change (c : ℝ) (h : GoodMarks x y) (h' : GoodMarks x y') (hne : y ≠ y') {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (s : co x y y' = -ε * |co x y y'|) (s' : co x y' y = ε * |co x y' y|) (h0 : co x y y' ≠ 0) (h0' : co x y' y ≠ 0) (J : Fld dWin) :
    targetField 4 ε (dil |co x y' y| (chordField c x y' J)) = dil |co x y y'| (chordField c x y J) := by
  have hμ : 0 < |co x y y'| := abs_pos.2 h0
  have hρ : 0 < |co x y' y| := abs_pos.2 h0'
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have m1 := mo_conf h
  have m1' := mo_conf h'
  have dl := dil_conf hμ
  have dl' := dil_conf hρ
  obtain ⟨p1, p2, p3⟩ := psi_conf hε0
  have e0 : targetField 4 ε = pullAdd hWin (localCoord (targetMap ε)) (fun _ => 0) := by
    funext k
    show pullAdd hWin _ (fun z => -chi 4 * targetArgument ε z) k = _
    rw [show chi 4 = 0 from InteractingSLE.WangWu.chiC_four]
    simp only [neg_zero, zero_mul]
  rw [e0, chord_eq c h, chord_eq c h', dil, dil,
    N4_6FieldCompose.pullAdd_comp m1.diff m1.inj m1.maps continuousOn_const dl.diff dl.inj dl.maps continuousOn_const,
    N4_6FieldCompose.pullAdd_comp m1'.diff m1'.inj m1'.maps continuousOn_const dl'.diff dl'.inj dl'.maps continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (m1'.diff.comp dl'.diff dl'.maps) (m1'.inj.comp dl'.inj dl'.maps) (m1'.maps.comp dl'.maps) continuousOn_const
      p1 p2 p3 continuousOn_const]
  simp only [add_zero]
  refine PullAddCongr.pullAdd_congr (V := hWin) (fun z hz => ?_) _ _
  have hz' : 0 < z.im := hz
  have hn : z ≠ -(ε : ℂ) := fun h => by rw [h] at hz'; simp at hz'
  show Mo x (P101.mid x y') (((|co x y' y| : ℝ) : ℂ) * localCoord (targetMap ε) z) = Mo x (P101.mid x y) (((|co x y y'| : ℝ) : ℂ) * z)
  have hv : localCoord (targetMap ε) z = ε * z / (ε + z) := N44_2Fin.psi_val hn
  have hzi : 0 < (((|co x y y'| : ℝ) : ℂ) * z).im := by rw [Complex.im_ofReal_mul]; exact mul_pos hμ hz'
  have hzn : ((|co x y y'| : ℝ) : ℂ) * z ≠ co x y y' := fun h => by rw [h, Complex.ofReal_im] at hzi; exact lt_irrefl _ hzi
  rw [← co_change h h' hne hzi.le hzn, hv]
  congr 1
  have s1 : ((co x y y' : ℝ) : ℂ) = -ε * ((|co x y y'| : ℝ) : ℂ) := by exact_mod_cast s
  have s2 : ((co x y' y : ℝ) : ℂ) = ε * ((|co x y' y| : ℝ) : ℂ) := by exact_mod_cast s'
  have hμc : ((|co x y y'| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
  have hd : (ε : ℂ) + z ≠ 0 := fun h => hn (by linear_combination h)
  generalize ((|co x y y'| : ℝ) : ℂ) = μ at *
  generalize ((|co x y' y| : ℝ) : ℂ) = ρ at *
  rw [s1, s2]
  have hd2 : μ * z - -ε * μ = μ * (ε + z) := by ring
  rw [hd2]
  field_simp

end Marks

theorem measurable_co {Ω : Type} [MeasurableSpace Ω] {X Y Y' : Ω → ℂ} (hX : Measurable X) (hY : Measurable Y) (hY' : Measurable Y') :
    Measurable fun ω => co (X ω) (Y ω) (Y' ω) := by
  have hm : Measurable fun ω => P101.mid (X ω) (Y ω) := by
    have h := hX.prodMk hY
    have h2 := P101.measurable_mid.comp h
    exact h2
  unfold co Mi
  refine Complex.measurable_re.comp ?_
  exact (hm.mul (hX.sub hY')).div (hY'.sub (hX.mul (hm.pow_const 2)))

/-- **The trunks agree.** -/
theorem ae_track (h3 : Q13_trunk) {c : ℝ} (hc : Fair c) {ν : Measure (ℂ × ℂ × ℂ)} (hν : TwoTargets ν) :
    ∀ᵐ w ∂ν.prod (levelLaw c), ∀ U : ℝ≥0, (∀ u ≤ U, tr c w.1.1 w.1.2.1 w.2 u ∉ arc w.1.1 w.1.2.1 w.1.2.2) →
      ∃ ψ, Track (tr c w.1.1 w.1.2.1 w.2) (tr c w.1.1 w.1.2.2 w.2) ψ U := by
  have := hν.1
  let X : ℂ × ℂ × ℂ → ℂ := fun e => e.1
  let Y : ℂ × ℂ × ℂ → ℂ := fun e => e.2.1
  let Y' : ℂ × ℂ × ℂ → ℂ := fun e => e.2.2
  have mX : Measurable X := measurable_fst
  have mY : Measurable Y := measurable_snd.fst
  have mY' : Measurable Y' := measurable_snd.snd
  let v : ℂ × ℂ × ℂ → ℝ := fun e => Real.log |co (X e) (Y e) (Y' e)|
  let v' : ℂ × ℂ × ℂ → ℝ := fun e => Real.log |co (X e) (Y' e) (Y e)|
  have mv : Measurable v := Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_co mX mY mY'))
  have mv' : Measurable v' := Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_co mX mY' mY))
  have g1 : ∀ᵐ e ∂ν, GoodMarks (X e) (Y e) := hν.2.mono fun _ h => h.1
  have g2 : ∀ᵐ e ∂ν, GoodMarks (X e) (Y' e) := hν.2.mono fun _ h => h.2.1
  have hl : ∀ᵐ k ∂zeroLaw, (line k).Simple ∧ halfChord (line k) ∧ ∀ u, 0 ≤ (trunkAt k u).im :=
    h3.2.2.2.mono fun k h => ⟨h.1.1, h.1.2.1, h.2.2.2.2.2.1⟩
  have a1 := ae_field' (ν := ν) hc mX mY g1 hl
  have a2 := ae_field' (ν := ν) hc mX mY' g2 hl
  have a3 := ae_cov (ν := ν) hc mX mY g1 mv
  have a4 := ae_cov (ν := ν) hc mX mY' g2 mv'
  have a5 := ae_dil (ν := ν) hc mX mY' g2 mv' (ae_target (Or.inl rfl))
  have a6 := ae_dil (ν := ν) hc mX mY' g2 mv' (ae_target (Or.inr rfl))
  have a7 : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks w.1.1 w.1.2.1 ∧ GoodMarks w.1.1 w.1.2.2 ∧ w.1.2.1 ≠ w.1.2.2 :=
    Measure.quasiMeasurePreserving_fst.ae hν.2
  filter_upwards [a1, a2, a3, a4, a5, a6, a7] with w b1 b2 b3 b4 b5 b6 b7 U hU
  obtain ⟨⟨x, y, y'⟩, J⟩ := w
  obtain ⟨g, g', hne⟩ := b7
  have hs := co_sign g g' hne
  have h0 : co x y y' ≠ 0 := fun h => by rw [h, zero_mul] at hs; exact lt_irrefl _ hs
  have h0' : co x y' y ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact lt_irrefl _ hs
  have ev : Real.exp (v (x, y, y')) = |co x y y'| := Real.exp_log (abs_pos.2 h0)
  have ev' : Real.exp (v' (x, y, y')) = |co x y' y| := Real.exp_log (abs_pos.2 h0')
  obtain ⟨ε, hε, s, s', H4⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ co x y y' = -ε * |co x y y'| ∧ co x y' y = ε * |co x y' y| ∧
      ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, (line (targetField 4 ε (dil |co x y' y| (chordField c x y' J)))).run t ≠ pole ∧
        ∀ q : ℝ, (line (targetField 4 ε (dil |co x y' y| (chordField c x y' J)))).run t = realPt q → 0 < ε * (q + ε)) →
        (((line (targetField 4 ε (dil |co x y' y| (chordField c x y' J)))).part 0 T).map (targetMap ε)).Prefix
          (line (dil |co x y' y| (chordField c x y' J))) := by
    rcases lt_or_gt_of_ne h0' with k | k
    · have k2 : 0 < co x y y' := by by_contra hn; exact absurd hs (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hn) k.le))
      refine ⟨-1, Or.inr rfl, by rw [abs_of_pos k2]; ring, by rw [abs_of_neg k]; ring, ?_⟩
      rw [← ev']; exact b6
    · have k2 : co x y y' < 0 := by by_contra hn; exact absurd hs (not_lt.2 (mul_nonneg (not_lt.1 hn) k.le))
      refine ⟨1, Or.inl rfl, by rw [abs_of_neg k2]; ring, by rw [abs_of_pos k]; ring, ?_⟩
      rw [← ev']; exact b5
  have H1 : line (dil |co x y' y| (chordField c x y' J)) = (line (chordField c x y' J)).map (dilation |co x y' y|⁻¹) := by
    rw [← ev']; exact b4
  have H2 : line (dil |co x y y'| (chordField c x y J)) = (line (chordField c x y J)).map (dilation |co x y y'|⁻¹) := by
    rw [← ev]; exact b3
  have hU' : ∀ u ≤ U, ∀ r : ℝ, trunkAt (chordField c x y J) u = r → r * co x y y' < co x y y' ^ 2 := fun u hu r hr => by
    by_contra hn
    refine hU u hu ?_
    show Mo x (P101.mid x y) (trunkAt (chordField c x y J) u) ∈ _
    rw [hr]
    exact arc_real g.1 (P101.mid_norm x y) (P101.mid_im g.1 g.2.1 g.2.2) (P101.mid_sq g.1 g.2.1).symm g'.2.1 g.2.2 g'.2.2 hne.symm
      (co_eq g g' hne) (not_lt.1 hn)
  obtain ⟨ψ, r1, r2, r3⟩ := follow h0 s' s hε h0' b1.1 b1.2.1 b2.1 b2.2.1 H1 H2 (field_change c g g' hne hε s s' h0 h0' J) H4 hU'
  refine ⟨ψ, r1, r2, fun u hu => ?_⟩
  show Mo x (P101.mid x y') (trunkAt (chordField c x y' J) (ψ u)) = Mo x (P101.mid x y) (trunkAt (chordField c x y J) u)
  rw [r3 u hu]
  refine co_change g g' hne (b1.2.2 u) fun h => ?_
  have := hU' u hu _ h
  rw [pow_two] at this; exact lt_irrefl _ this

end CriticalFK.P466
