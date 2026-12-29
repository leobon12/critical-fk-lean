import CriticalFK.P452Weight

/-! P452: **`Q10_exist`**: existence of the kernels of a chain and of a bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452
open CriticalFK.S42 (Masses IsChainKernel IsBeadKernel freeChain lens)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {Q B : L → Measure (Chain L)}

/-! ## Existence -/

instance chain_standard : StandardBorelSpace S42.LChain :=
  have : StandardBorelSpace (Option (ℝ × L)) := IGBlueprint.Lib.N79_1Std.option_standard
  inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × L)))

instance chain_nonempty : Nonempty S42.LChain := ⟨fun _ => none⟩

theorem exists_chain (M : Masses n1 n3 c) : ∃ Q, IsChainKernel n1 n3 Q := by
  have mw := measurable_ex 1 1
  have mp : Measurable fun r : S42.LChain => (lens r, r) := measurable_lens.prodMk measurable_id
  let ρ : Measure (L × S42.LChain) := ((freeChain n3).map fun r => (lens r, r)).withDensity fun q => ex 1 1 q.1
  have hρ : ∀ {H : L × S42.LChain → ℝ≥0∞}, Measurable H → ∫⁻ q, H q ∂ρ = ∫⁻ r, ex 1 1 (lens r) * H (lens r, r) ∂freeChain n3 := fun {H} hH =>
    (lintegral_withDensity_eq_lintegral_mul _ (mw.comp measurable_fst) hH).trans (lintegral_map ((mw.comp measurable_fst).mul hH) mp)
  have hl : ∀ {G : L → ℝ≥0∞}, Measurable G → ∫⁻ r, G (lens r) ∂freeChain n3 = ∫⁻ p, G p ∂den n1 := fun {G} hG => by
    rw [← lens_law M, lintegral_map hG measurable_lens]
  have fρ : IsFiniteMeasure ρ := ⟨by
    obtain ⟨Φ, -, -, h⟩ := expo M zero_le_one zero_le_one (by norm_num)
    have h1 := hρ (H := fun _ => 1) measurable_const
    simp only [lintegral_one, mul_one] at h1
    rw [h1, hl mw, h]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨fun p => (ρ.condKernel p).map Chain.mk, (Measure.measurable_map _ Chain.measurable_mk).comp ρ.condKernel.measurable,
    fun p => ⟨by rw [Measure.map_apply Chain.measurable_mk MeasurableSet.univ]; exact measure_univ⟩, fun G F hG hF => ?_⟩
  have mF := mk_test hF
  have mI : Measurable fun p : L => (ex 1 1 p)⁻¹ := mw.inv
  have can : ∀ (p : L) (x : ℝ≥0∞), ex 1 1 p * ((ex 1 1 p)⁻¹ * x) = x := fun p x => by
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ex_pos 1 1 p).ne' (ex_ne_top 1 1 p), one_mul]
  have m1 : Measurable fun q : L × S42.LChain => (ex 1 1 q.1)⁻¹ * (G q.1 * F (Chain.mk q.2)) :=
    (mI.comp measurable_fst).mul ((hG.comp measurable_fst).mul (mF.comp measurable_snd))
  have mK : Measurable fun p : L => ∫⁻ r, F (Chain.mk r) ∂ρ.condKernel p := (Measure.measurable_lintegral mF).comp ρ.condKernel.measurable
  have m2 : Measurable fun p : L => (ex 1 1 p)⁻¹ * (G p * ∫⁻ r, F (Chain.mk r) ∂ρ.condKernel p) := mI.mul (hG.mul mK)
  have h1 : ∫⁻ r, G (lens r) * F (Chain.mk r) ∂freeChain n3 = ∫⁻ q, (ex 1 1 q.1)⁻¹ * (G q.1 * F (Chain.mk q.2)) ∂ρ := by
    rw [hρ m1]; simp only [can]
  have h2 : ∫⁻ q, (ex 1 1 q.1)⁻¹ * (G q.1 * F (Chain.mk q.2)) ∂ρ = ∫⁻ q, (ex 1 1 q.1)⁻¹ * (G q.1 * ∫⁻ r, F (Chain.mk r) ∂ρ.condKernel q.1) ∂ρ := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [Measure.lintegral_compProd m1, Measure.fst, lintegral_map (by
      simp only [lintegral_const_mul _ (mF.const_mul _), lintegral_const_mul _ mF]; exact m2) measurable_fst]
    simp only [lintegral_const_mul _ (mF.const_mul _), lintegral_const_mul _ mF]
  have h3 := hρ (m2.comp measurable_fst)
  simp only [Function.comp, can] at h3
  rw [h1, h2, h3]
  have mGK : Measurable fun p : L => G p * ∫⁻ r, F (Chain.mk r) ∂ρ.condKernel p := hG.mul mK
  rw [hl mGK, lint_den M.meas1 mGK]
  simp only [lintegral_map hF Chain.measurable_mk]

/-- The law in a bead: the mixture in (C2), normalised. -/
def mix (n1 : ℝ → ℝ → ℝ≥0∞) (Q : L → Measure (Chain L)) (p : L) : Measure (Chain L) :=
  if R n1 Q (fun _ => 1) p ≠ 0 ∧ R n1 Q (fun _ => 1) p ≠ ⊤ then (R n1 Q (fun _ => 1) p)⁻¹ •
    ((volume.restrict (Ioi (0 : ℝ))).withDensity fun m => ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1 m p.2).bind fun m => Q (m, p.2)
  else Measure.dirac default

theorem lint_mix (h1 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hQ : Measurable Q) {F : Chain L → ℝ≥0∞} (hF : Measurable F) (p : L) :
    ∫⁻ y, F y ∂mix n1 Q p = if R n1 Q (fun _ => 1) p ≠ 0 ∧ R n1 Q (fun _ => 1) p ≠ ⊤ then (R n1 Q (fun _ => 1) p)⁻¹ * R n1 Q F p else F default := by
  unfold mix
  split_ifs with h
  · have m1 : Measurable fun m : ℝ => (m, p.2) := measurable_id.prodMk measurable_const
    have m2 : Measurable fun m : ℝ => ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1 m p.2 := (((measurable_id.const_add _).pow_const _).ennreal_ofReal).mul (h1.comp m1)
    have m3 : Measurable fun m : ℝ => Q (m, p.2) := hQ.comp m1
    rw [lintegral_smul_measure, smul_eq_mul, Measure.lintegral_bind m3.aemeasurable hF.aemeasurable]
    refine congrArg _ ((lintegral_withDensity_eq_lintegral_mul _ m2 ((meas_test hQ hF).comp m1)).trans ?_)
    unfold R
    exact lintegral_congr fun m => by simp only [Pi.mul_apply, Function.comp, mul_assoc]
  · exact lintegral_dirac' _ hF

theorem Q10_exist_of : CriticalFK.S42.Q10_exist := by
  intro n1 n3 c M
  obtain ⟨Q, hQ⟩ := exists_chain M
  have mR := meas_R M.meas1 hQ.meas (F := fun _ => 1) measurable_const
  refine ⟨Q, mix n1 Q, hQ, ⟨?_, fun p => ⟨?_⟩, ENNReal.ofReal c, ENNReal.ofReal_pos.2 M.pos, ENNReal.ofReal_lt_top, fun G F hG hF => ?_⟩⟩
  · refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have mA : Measurable (A.indicator (1 : Chain L → ℝ≥0∞)) := measurable_one.indicator hA
    simp only [← test_set hA, lint_mix M.meas1 hQ.meas mA]
    exact Measurable.ite ((mR (measurableSet_singleton 0)).compl.inter (mR (measurableSet_singleton ⊤)).compl)
      (mR.inv.mul (meas_R M.meas1 hQ.meas mA)) measurable_const
  · rw [← lintegral_one, lint_mix M.meas1 hQ.meas measurable_const]
    split_ifs with h
    · exact ENNReal.inv_mul_cancel h.1 h.2
    · rfl
  · rw [bead_rhs M.meas1 hQ hG hF, ← lintegral_const_mul _ (meas_GR M.meas1 hQ.meas hG hF)]
    refine lintegral_congr_ae ?_
    filter_upwards [M.second, n3_pos M, n3_fin M] with p h1 h2 h3
    rw [← R_one hQ.prob p] at h1
    rw [h1] at h2 h3
    have r0 : R n1 Q (fun _ => 1) p ≠ 0 := right_ne_zero_of_mul h2
    have rt : R n1 Q (fun _ => 1) p ≠ ⊤ := fun h => by
      rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 M.pos).ne'] at h3; exact lt_irrefl _ h3
    simp only [lint_mix M.meas1 hQ.meas hF p, ne_eq, r0, rt, not_false_eq_true, and_self, ite_true]
    rw [h1]
    calc _ = ENNReal.ofReal c * (G p * R n1 Q F p) * (R n1 Q (fun _ => 1) p * (R n1 Q (fun _ => 1) p)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel r0 rt, mul_one]

end CriticalFK.P452
