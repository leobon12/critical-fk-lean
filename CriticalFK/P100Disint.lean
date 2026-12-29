import CriticalFK.P100Zone
import CriticalFK.P104Law

/-! The measure of strip lifts as a mixture over splits, disks with that split and translations. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open P110 (tra)

variable {γ : ℝ}

theorem lint_total (C : ℝ) (hC : 0 < C) {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ z, u (total z) ∂splitIntensity γ C = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C * s ^ (-index γ)) * u s := by
  have mt : Measurable fun z : Split => total z := measurable_fst.add measurable_snd
  have mρ : Measurable fun z : Split => ENNReal.ofReal (C * total z ^ (-1 - index γ)) := ((mt.pow_const _).const_mul C).ennreal_ofReal
  have m2 : Measurable fun z : Split => u (total z) := hu.comp mt
  unfold splitIntensity
  rw [lintegral_withDensity_eq_lintegral_mul _ mρ m2, lintegral_polar (mρ.mul m2)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  have h3 : ∀ t : ℝ, total (s * t, s * (1 - t)) = s := fun t => by unfold total; ring
  simp only [Pi.mul_apply, Function.comp, h3, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, mul_one]
  rw [← mul_assoc, ← ENNReal.ofReal_mul hs'.le]
  congr 2
  rw [show -1 - index γ = -index γ - 1 by ring, Real.rpow_sub_one hs'.ne']
  field_simp

theorem quotient_disk (h1 : U4_4_strip) (h : Subcritical γ) {Φ : S04.StripField → ℝ≥0∞} (hΦ : Measurable Φ)
    (hi : ∀ h t, Φ (tra γ t h) = Φ h) :
    ∫⁻ l, Φ (liftField l) ∂diskQuotient γ = ∫⁻ z, ∫⁻ d, Φ (seenFrom γ d) ∂S05.J γ z ∂splitIntensity γ (diskConstant γ) := by
  obtain ⟨C, hC, H⟩ := quotient_kernel h
  obtain ⟨-, -, ml, -, -, -, -, hc, hs, -⟩ := h1 γ h
  suffices e : C = diskConstant γ from e ▸ (H Φ hΦ).2 hi
  have h2 : γ ≠ 2 := h.2.2.ne
  have mS := measurable_splitOfField h2
  have mt : Measurable fun z : Split => total z := measurable_fst.add measurable_snd
  set u : ℝ → ℝ≥0∞ := (Icc (1 : ℝ) 2).indicator 1 with hu
  have mu : Measurable u := measurable_one.indicator measurableSet_Icc
  have a1 : ∫⁻ l, u (total (splitOfField γ (liftField l))) ∂diskQuotient γ = ∫⁻ z, u (total z) ∂splitIntensity γ (diskConstant γ) := by
    rw [← hs, lintegral_map (f := fun z => u (total z)) (mu.comp mt) (show Measurable (splitOfLift γ) from mS.comp ml)]; rfl
  have a2 := (H (fun h => u (total (splitOfField γ h))) (mu.comp (mt.comp mS))).1
  have a3 : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (C * s ^ (-index γ)) * ∫⁻ H, u (total (splitOfField γ H)) ∂P110.stripLaw γ s =
      ENNReal.ofReal (C * s ^ (-index γ)) * u s := fun s hs' => by
    congr 1
    have hp := P101.shape_prob (Or.inl (P107.sub4 h))
    unfold P110.stripLaw
    rw [lintegral_map (f := fun h => u (total (splitOfField γ h))) (mu.comp (mt.comp mS)) (P110.measurable_field γ s)]
    refine (lintegral_congr_ae (g := fun _ => u s) ?_).trans (by simp)
    filter_upwards [P104.circ_ae (P107.sub4 h) hs'] with ω hω
    have e : total (splitOfField γ (S04.diskField γ s ω)) = s := by
      have h0 : 0 ≤ s := le_of_lt hs'
      have := hω.2.1
      change (S04.arcMeasure _ (-1) 1 univ).toReal + ((((P104.smp γ s ω).2.2 : Measure ℂ) univ).toReal - _) = s
      rw [this, ENNReal.toReal_ofReal h0]
      exact add_sub_cancel _ _
    show u (total (splitOfField γ (S04.diskField γ s ω))) = u s
    rw [e]
  rw [setLIntegral_congr_fun measurableSet_Ioi a3, a1, lint_total _ hc mu] at a2
  -- compare the constants on `[1,2]`
  have key : ∀ C' : ℝ, 0 < C' → ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C' * s ^ (-index γ)) * u s =
      ENNReal.ofReal C' * ∫⁻ s in Icc (1 : ℝ) 2, ENNReal.ofReal (s ^ (-index γ)) := fun C' hC' => by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs1 : s ∈ Icc (1 : ℝ) 2
    · have : s ∈ Ioi (0 : ℝ) := lt_of_lt_of_le one_pos hs1.1
      rw [indicator_of_mem this, indicator_of_mem hs1, hu, indicator_of_mem hs1, Pi.one_apply, mul_one, ENNReal.ofReal_mul hC'.le]
    · rw [indicator_of_notMem hs1]
      by_cases hs0 : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hs0, hu, indicator_of_notMem hs1, mul_zero]
      · rw [indicator_of_notMem hs0]
  have hI := h.1
  set I : ℝ≥0∞ := ∫⁻ s in Icc (1 : ℝ) 2, ENNReal.ofReal (s ^ (-index γ))
  have b0 : 0 ≤ index γ := by unfold index kappa; positivity
  have i1 : I ≤ 1 := by
    calc I ≤ ∫⁻ s in Icc (1 : ℝ) 2, 1 := setLIntegral_mono measurable_const fun s hs => by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hs.1 (neg_nonpos.2 b0))
      _ = 1 := by simp; norm_num
  have i0 : I ≠ 0 := by
    have : ENNReal.ofReal ((2 : ℝ) ^ (-index γ)) ≤ I := by
      calc ENNReal.ofReal ((2 : ℝ) ^ (-index γ)) = ∫⁻ s in Icc (1 : ℝ) 2, ENNReal.ofReal ((2 : ℝ) ^ (-index γ)) := by
            simp; norm_num
        _ ≤ I := setLIntegral_mono' measurableSet_Icc fun s hs =>
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos hs.1) hs.2 (neg_nonpos.2 b0))
    exact (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by positivity)) this).ne'
  rw [key _ hc, key _ hC] at a2
  have := (ENNReal.mul_left_inj i0 (i1.trans_lt ENNReal.one_lt_top).ne).1 a2
  exact ((ENNReal.ofReal_eq_ofReal_iff hc.le hC.le).1 this).symm

/-- **The strip measure as a mixture over splits, disks and translations.** -/
theorem disint (h1 : U4_4_strip) (h : Subcritical γ) {Φ : S04.StripField → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ l, Φ (liftField l) ∂sigmaD γ =
      ∫⁻ z, ∫⁻ d, ∫⁻ v, Φ (tra γ v (seenFrom γ d)) ∂volume ∂S05.J γ z ∂splitIntensity γ (diskConstant γ) := by
  obtain ⟨-, -, ml, -, -, e, -⟩ := h1 γ h
  have sf : SFinite (diskQuotient γ) := by rw [P105.diskQuotient_eq h]; infer_instance
  have m0 : Measurable fun p : S04.StripField × ℝ => Φ (tra γ p.2 p.1) := hΦ.comp (P110.measurable_tra γ)
  have m2 : Measurable fun l : Lift => Φ (liftField l) := hΦ.comp ml
  have m3 : Measurable fun p : Lift × ℝ => Φ (liftField (translateLift p.2 p.1)) := m2.comp measurable_act
  rw [← e, lintegral_map (f := fun l => Φ (liftField l)) m2 measurable_act, lintegral_prod _ m3.aemeasurable]
  simp only [lift_tra γ]
  refine quotient_disk h1 h (Φ := fun x => ∫⁻ v, Φ (tra γ v x)) m0.lintegral_prod_right' fun x t => ?_
  simp only [P110.tra_tra]
  exact lintegral_add_right_eq_self (fun v => Φ (tra γ v x)) t

/-- Almost sure facts of the strip pass to almost all splits, disks and translations. -/
theorem ae_disint (h1 : U4_4_strip) (h : Subcritical γ) {p : S04.StripField → Prop} (hp : ∀ᵐ l ∂sigmaD γ, p (liftField l)) :
    ∀ᵐ z ∂splitIntensity γ (diskConstant γ), ∀ᵐ d ∂S05.J γ z, ∀ᵐ v : ℝ, p (tra γ v (seenFrom γ d)) := by
  obtain ⟨-, sD, ml, -⟩ := h1 γ h
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 ((ae_map_any ml).2 hp))
  have mi : Measurable (N.indicator (1 : S04.StripField → ℝ≥0∞)) := measurable_one.indicator mN
  have m0 : Measurable fun q : S04.StripField × ℝ => N.indicator (1 : S04.StripField → ℝ≥0∞) (tra γ q.2 q.1) := mi.comp (P110.measurable_tra γ)
  have m1 : Measurable fun d : MarkedD => ∫⁻ v, N.indicator (1 : S04.StripField → ℝ≥0∞) (tra γ v (seenFrom γ d)) :=
    m0.lintegral_prod_right'.comp (measurable_seenFrom γ)
  have m2 : Measurable fun z : Split => ∫⁻ d, ∫⁻ v, N.indicator (1 : S04.StripField → ℝ≥0∞) (tra γ v (seenFrom γ d)) ∂volume ∂S05.J γ z :=
    (Measure.measurable_lintegral m1).comp (P101.measurable_J (Or.inl (P107.sub4 h)))
  have e := disint h1 h mi
  rw [← lintegral_map (f := N.indicator (1 : S04.StripField → ℝ≥0∞)) mi ml, lintegral_indicator_one mN, h0] at e
  filter_upwards [(lintegral_eq_zero_iff m2).1 e.symm] with z hz
  filter_upwards [(lintegral_eq_zero_iff m1).1 hz] with d hd
  have m3 : Measurable fun v : ℝ => N.indicator (1 : S04.StripField → ℝ≥0∞) (tra γ v (seenFrom γ d)) := m0.comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff m3).1 hd] with v hv
  by_contra hn
  have := indicator_of_mem (hN hn) (1 : S04.StripField → ℝ≥0∞)
  rw [this] at hv
  exact one_ne_zero hv

end CriticalFK.P100
#print axioms CriticalFK.P100.disint
#print axioms CriticalFK.P100.ae_disint
