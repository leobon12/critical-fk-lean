import CriticalFK.P750Alive
import CriticalFK.P471CriticalCollar

/-! P750: at the time when a target on the clockwise side is swallowed, the length of this side is
at most the parent length between the two targets. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P750
open S05 S04 P114
open P112 (Marks)
open P106 (Gen drv dom)
open QuantumZipper (H fwdMap)
open P104 (LM)
open P471 (parentHalf)
variable {d : MarkedD} {g : Geometry}

/-- The label of a point of the line, read from the target. -/
theorem label_of_line {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s) {t : ℂ}
    (ht : ‖t‖ = 1) {q x : ℝ} (hq : 0 < q) (hqs : q < s)
    (h : ν (pp t '' Ici x) = ENNReal.ofReal q) : lab ν t s false q = pp t x := by
  have := label_high hν.1 ht hν.2.1 hq hqs h fun z hz => by
    rw [← h]; exact high_lt hs hν ht hz
  simpa [lab] using this

theorem line_of_label {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (hν : CircleLength ν s) {t : ℂ}
    (ht : ‖t‖ = 1) {q x : ℝ} (hq : 0 < q) (hqs : q < s) (h : lab ν t s false q = pp t x) :
    ν (pp t '' Ici x) = ENNReal.ofReal q := by
  obtain ⟨x₀, h1, h2⟩ := exists_high hs hν ht hq hqs
  have h3 : pp t x₀ = pp t x := by rw [← h1, ← h]; simp [lab]
  rwa [pp_inj ht h3] at h2

theorem side_le_gap (hd : Marks d) (hg : Gen g) {T : ℝ≥0}
    (hm : 0 < mass (stateAt 2 d g T))
    (hC : CircleLength (stateAt 2 d g T).boundary (mass (stateAt 2 d g T)))
    (HA : P291.CG {0}ᶜ (parentHalf d)) {s : ℝ} (hs : 0 < s)
    (hν : CircleLength (LM 2 (parentHalf d)) s) {m q : ℝ} (hq : 0 < q) (hqm : q < m) (hms : m < s)
    (hroot : lab (LM 2 (parentHalf d)) d.2 s false m = d.1.2)
    {X : ℝ} (hX : Ma d X = lab (LM 2 (parentHalf d)) d.2 s false q)
    (hsw : InteractingSLE.RealSwallowAt (drv g) X T) : (splitAt 2 d g T).1 ≤ q := by
  set ν := LM 2 (parentHalf d) with hνd
  have hfin : IsFiniteMeasure ν := P91.CircleLength.finite hν
  obtain ⟨a0, b0, ha0, hma⟩ := ma_affine hd
  have hqs := hqm.trans hms
  have mX : ν (pp d.2 '' Ici (a0 * X + b0)) = ENNReal.ofReal q :=
    line_of_label hs hν hd.2.1 hq hqs (by rw [← hX, hma])
  have m0 : ν (pp d.2 '' Ici b0) = ENNReal.ofReal m := by
    refine line_of_label hs hν hd.2.1 (hq.trans hqm) hms ?_
    have := hma 0
    rw [mul_zero, zero_add, Complex.ofReal_zero, ma_zero] at this
    rw [hroot, this]
  have hX0 : 0 < X := by
    by_contra k
    have h1 : a0 * X + b0 ≤ b0 := by nlinarith [not_lt.1 k]
    have h2 : ν (pp d.2 '' Ici b0) ≤ ν (pp d.2 '' Ici (a0 * X + b0)) :=
      measure_mono (image_mono (Ici_subset_Ici.2 h1))
    rw [m0, mX] at h2
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hq.le).1 h2) (not_le.2 hqm)
  by_contra hlt
  have hlt : q < sideValue (splitAt 2 d g T) false := not_le.1 hlt
  obtain ⟨a, b, hA⟩ := exists_aff hd hg T
  obtain ⟨W, hW⟩ := exists_scale hd hg hA hm hC false
  set S := sideValue (splitAt 2 d g T) false with hS
  have hmid : (q + S) / 2 ∈ Ioo 0 S := ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, hyal, hyl⟩ := near hg.drv_cont hg.drv_zero false hX0 (by simpa [sg] using hsw)
    (hW.pos _ hmid)
  have hy0 := hX0.trans hy
  -- the parent label of the alive point
  set q' := (ν (pp d.2 '' Ici (a0 * y + b0))).toReal with hq'
  have e' : ν (pp d.2 '' Ici (a0 * y + b0)) = ENNReal.ofReal q' :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have p' : 0 < q' :=
    ENNReal.toReal_pos (zero_le.trans_lt (high_lt hs hν hd.2.1 (lt_add_one _))).ne' (measure_ne_top _ _)
  have l' : q' < q := by
    have h1 := high_lt hs hν hd.2.1 (show a0 * X + b0 < a0 * y + b0 by nlinarith)
    rw [mX, e'] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff hq).1 h1
  have hlab : lab ν d.2 s false q' = Ma d y := by
    rw [hma, label_of_line hs hν hd.2.1 p' (l'.trans hqs) e']
  have hR := nbd_rel hd hg T
  have hO : ∀ r ∈ Icc 0 q', lab ν d.2 s false r ∈ {z | Nbd d g T z} := by
    rintro r ⟨r0, r1⟩
    rcases r0.eq_or_lt with h | h
    · rw [← h, lab_zero]; exact hR.mem
    have hrs := r1.trans_lt (l'.trans hqs)
    obtain ⟨x, h1, h2⟩ := exists_high hs hν hd.2.1 h hrs
    have hx : a0 * y + b0 ≤ x := by
      by_contra k
      have h3 := high_lt hs hν hd.2.1 (not_le.1 k)
      rw [h2, e'] at h3
      exact absurd ((ENNReal.ofReal_lt_ofReal_iff h).1 h3) (not_lt.2 r1)
    have hyz : y ≤ (x - b0) / a0 := by rw [le_div_iff₀ ha0]; linarith
    have h4 : lab ν d.2 s false r = Ma d (((x - b0) / a0 : ℝ) : ℂ) := by
      rw [hma, mul_div_cancel₀ _ ha0.ne', sub_add_cancel, ← h1]; simp [lab]
    show Nbd d g T _
    rw [h4]
    refine (nbd_iff hd hg T (hy0.trans_le hyz).ne').1 ?_
    have := alv_mono hg.drv_cont hg.drv_zero false T.coe_nonneg hy0 hyz hyal
    simpa [sg] using this
  obtain ⟨eB, nB⟩ := pos_boundary hm
  have htr : Transports (tch d g T) {z | Nbd d g T z} ν (stateAt 2 d g T).boundary := by
    intro E hE hEc
    rw [eB]
    exact P471.critical_transport_rel HA (fun z => hν.2.2.1 z) (fun z => eB ▸ hC.2.2.1 z)
      hR (P471.state_parent_half hd hg.tame hg.full0 T) nB hE hEc
  obtain ⟨-, l2⟩ := labels hR hs hν (by rw [eB]; exact LM_off _ _)
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm htr p' (l'.trans hqs) false hO
  have k1 : tch d g T ((stateAt 2 d g T).prime false q') = Ma d y := by
    rw [prime_eq, ← hlab]; exact l2 q' ⟨p'.le, le_rfl⟩
  have hyal' : Alv (drv g) y T := by simpa [sg] using hyal
  have k2 := alive_chart hd hg hA hyal'
  have hq'S : q' ∈ Ioo 0 S := ⟨p', l'.trans hlt⟩
  have ht := (tgt_spec hd hg.tame hg.full0 T).1
  have hOy : Ma d y ∈ {z | Nbd d g T z} := hlab ▸ hO q' ⟨p'.le, le_rfl⟩
  have k3 := hR.inj (by rw [hW.eq q' hq'S]; exact pp_norm ht _) (pp_norm ht _)
    (by rw [k1]; exact hOy) (k1.trans k2.symm)
  rw [hW.eq q' hq'S] at k3
  have k4 := pp_inj ht k3
  have k5 : W q' = (fwdMap (drv g) T y).re := by
    have := mul_left_cancel₀ hA.pos.ne' (add_right_cancel k4)
    simpa [sg] using this
  have k6 := hW.anti q' hq'S _ hmid (by linarith)
  rw [k5] at k6
  have k7 : (fwdMap (drv g) T y).re < W ((q + S) / 2) := by simpa [rl, sg] using hyl
  exact lt_asymm k6 k7

#print axioms side_le_gap
end CriticalFK.P750
