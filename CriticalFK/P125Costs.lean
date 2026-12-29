import CriticalFK.P125Whole

/-! P125. **`U4_6_costs`**, from the clauses `NormalizedProxy proxy`, `gamma0 ∈ (0,2)`,
`xiGamma gamma0 = xi0`, `Q gamma0 = Q0` of `D4_6_proxy_repaired`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P125

lemma convex_rect {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J) : Convex ℝ (I ×ℂ J) :=
  (hI.linear_preimage Complex.reLm).inter (hJ.linear_preimage Complex.imLm)

lemma co_preimage (k : Fin 4) (S : Set ℂ) : co 0 (fr 1 k) ⁻¹' S = (fun u => fr 1 k * u) '' S := by
  have h := fr_ne one_pos k
  ext w
  constructor
  · exact fun hw => ⟨_, hw, by simp only [co, sub_zero]; field_simp⟩
  · rintro ⟨u, hu, rfl⟩
    show co 0 (fr 1 k) (fr 1 k * u) ∈ S
    simpa [co, h] using hu

lemma stU_eq (k : Fin 4) : stU k = (fun u => fr 1 k * u) '' (Ioo (-(7 / 5)) (7 / 5) ×ℂ Ioo (28 / 25) (32 / 25)) := by
  rw [← co_preimage]; ext w; simp [stU, Complex.mem_reProdIm, and_assoc]
lemma stA_eq (k : Fin 4) : stA k = (fun u => fr 1 k * u) '' (Icc (-(27 / 20)) (-(27 / 20)) ×ℂ Icc (23 / 20) (5 / 4)) := by
  rw [← co_preimage]; ext w; simp [stA, Complex.mem_reProdIm]
lemma stB_eq (k : Fin 4) : stB k = (fun u => fr 1 k * u) '' (Icc (27 / 20) (27 / 20) ×ℂ Icc (23 / 20) (5 / 4)) := by
  rw [← co_preimage]; ext w; simp [stB, Complex.mem_reProdIm]

/-- The conditions on a crossing problem under which all moments are finite. -/
structure Good (U A B : Set ℂ) : Prop where
  oU : IsOpen U
  cU : IsConnected U
  kA : IsCompact A
  kB : IsCompact B
  cA : IsConnected A
  cB : IsConnected B
  sA : A ⊆ U
  sB : B ⊆ U
  dj : Disjoint A B
  nA : ¬ A.Subsingleton
  nB : ¬ B.Subsingleton

theorem st_good (k : Fin 4) : Good (stU k) (stA k) (stB k) := by
  have h := fr_ne one_pos k
  have hc : Continuous fun u => fr 1 k * u := continuous_const.mul continuous_id
  have hi : Function.Injective fun u => fr 1 k * u := mul_right_injective₀ h
  have seg : ∀ a : ℝ, IsConnected (Icc a a ×ℂ Icc (23 / 20 : ℝ) (5 / 4)) := fun a =>
    (convex_rect (convex_Icc _ _) (convex_Icc _ _)).isConnected ⟨⟨a, 6 / 5⟩, by simp [Complex.mem_reProdIm]; norm_num⟩
  have two : ∀ a : ℝ, ¬ (Icc a a ×ℂ Icc (23 / 20 : ℝ) (5 / 4)).Subsingleton := fun a hs => by
    have := hs (x := ⟨a, 23 / 20⟩) (by simp [Complex.mem_reProdIm]; norm_num) (y := ⟨a, 5 / 4⟩)
      (by simp [Complex.mem_reProdIm]; norm_num)
    have := congrArg Complex.im this
    norm_num at this
  have cp : ∀ a : ℝ, IsCompact (Icc a a ×ℂ Icc (23 / 20 : ℝ) (5 / 4)) := fun a => isCompact_Icc.reProdIm isCompact_Icc
  constructor
  · refine IsOpen.preimage (continuous_co _ _) ?_
    exact (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
  · rw [stU_eq]
    refine ((convex_rect (convex_Ioo _ _) (convex_Ioo _ _)).isConnected ⟨⟨0, 6 / 5⟩, ?_⟩).image _ hc.continuousOn
    simp [Complex.mem_reProdIm]; norm_num
  · rw [stA_eq]; exact (cp _).image hc
  · rw [stB_eq]; exact (cp _).image hc
  · rw [stA_eq]; exact (seg _).image _ hc.continuousOn
  · rw [stB_eq]; exact (seg _).image _ hc.continuousOn
  · rintro w ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, by linarith, by linarith⟩
  · rintro w ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; norm_num, by rw [h1]; norm_num, by linarith, by linarith⟩
  · refine Set.disjoint_left.2 fun w h1 h2 => ?_
    have := h1.1.symm.trans h2.1
    norm_num at this
  · rw [stA_eq]; exact fun h => two _ (Set.subsingleton_of_image hi _ h)
  · rw [stB_eq]; exact fun h => two _ (Set.subsingleton_of_image hi _ h)

theorem U4_6_costs_of (hD : S06.D4_6_proxy_repaired) : S06.U4_6_costs := by
  have hm : Measurable S06.proxy := hD.1.1.measurable
  intro U A B hU hUc hA hB hAc hBc hAU hBU hAB hA' hB' p hp
  obtain ⟨C, hC, hX⟩ := set_moments hD hU hUc hA hB hAc hBc hAU hBU hAB hA' hB' hp
  have hst := fun k => set_moments hD (st_good k).oU (st_good k).cU (st_good k).kA (st_good k).kB (st_good k).cA
    (st_good k).cB (st_good k).sA (st_good k).sB (st_good k).dj (st_good k).nA (st_good k).nB hp
  choose C' hC' hW using hst
  have hs : 0 ≤ 3 ^ p * (4 ^ p * ∑ k, C' k) := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => (hC' k).le
    positivity
  refine ⟨C + 3 ^ p * (4 ^ p * ∑ k, C' k), by linarith, fun {Ω} _ P _ h hh z r hr => ?_⟩
  have hmh : Measurable fun ω => S06.proxy (h ω) := hm.comp hh.1.measurable
  have hN : Measurable fun ω => ENNReal.ofReal (nrm (h ω) r z) :=
    ((nrm_measurable r z).comp hh.1.measurable).ennreal_ofReal
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hc : Continuous (aff r z) := (continuous_const.mul continuous_id).add continuous_const
  have ho : ∀ {V : Set ℂ}, IsOpen V → IsOpen (aff r z '' V) := fun {V} hV => by
    have : aff r z '' V = (fun w => (w - z) / r) ⁻¹' V := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        show (r * u + z - z) / r ∈ V
        rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ hr']
      · exact fun hw => ⟨_, hw, by simp only [aff]; field_simp; ring⟩
    rw [this]
    exact hV.preimage ((continuous_id.sub continuous_const).div_const _)
  have aeS : ∀ {V E F : Set ℂ}, IsOpen V → IsCompact E → IsCompact F → AEMeasurable (fun ω =>
      S06.setCost (ext (S06.proxy (h ω))) (aff r z '' V) (aff r z '' E) (aff r z '' F) /
        ENNReal.ofReal (nrm (h ω) r z)) P := fun hV hE hF =>
    (aem_setCost_ext hmh (ho hV) (hE.image hc).measurableSet (hF.image hc).measurableSet).div hN.aemeasurable
  refine ⟨aeS hU hA hB, (aem_winding_ext hmh z r).div hN.aemeasurable, ((hX P h hh z r hr).1).trans
    (ENNReal.ofReal_le_ofReal (by linarith)), ((hX P h hh z r hr).2).trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩
  have hb : ∀ ω, (S06.windingCost (ext (S06.proxy (h ω))) z r / ENNReal.ofReal (nrm (h ω) r z)) ^ p ≤
      ENNReal.ofReal (3 ^ p * 4 ^ p) * ∑ k, (S06.setCost (ext (S06.proxy (h ω))) (aff r z '' stU k) (aff r z '' stA k)
        (aff r z '' stB k) / ENNReal.ofReal (nrm (h ω) r z)) ^ p := fun ω => by
    have h1 := winding_strips (S06.proxy (h ω)) (z := z) (z₀ := z) hr (by simp; positivity)
    refine (ENNReal.rpow_le_rpow (ENNReal.div_le_div_right h1 _) hp.le).trans ?_
    rw [mul_div_assoc, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_mul (by positivity), mul_assoc,
      ← ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]
    refine mul_le_mul' le_rfl ?_
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact (sum_rpow_le _ _ hp).trans (le_of_eq (by simp))
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum' _ fun k _ =>
    (aeS (st_good k).oU (st_good k).kA (st_good k).kB).pow_const p]
  refine (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => (hW k P h hh z r hr).1)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (hC' k).le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by rw [mul_assoc]; linarith)

end CriticalFK.P125
