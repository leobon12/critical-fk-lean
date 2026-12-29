import CriticalFK.P467Len
import CriticalFK.P467Lvl

/-! P467, part 22: the kernels of `S44DefsNest` are the conditional laws of `P467Cut`: laws of ψ are invariant under dilations; a function of the
surface with a field integrates over `D_2` as over the marked disks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

/-! ## Dilations of the auxiliary field -/

theorem dp_aff {a : ℝ} (ha : 0 < a) (b : Bool) (c : ℝ) (ψ : HField) : dp a (aff b c ψ) = aff b c (dp a ψ) := by
  have C := conf_mul_half ha
  have h1 : ∀ g : HField, dp a (shift g c) = shift (dp a g) c := fun g => by
    have := S08J.chg_shift (γ := 0) C g c
    rwa [chg_zero, chg_zero] at this
  unfold aff
  rw [h1]
  cases b
  · have h2 := N34_5FinDsk.pull_neg (b := fun _ => (0 : ℝ)) C.diff C.inj C.maps continuousOn_const ψ
    simp only [neg_zero] at h2
    exact congrArg (fun g => shift g c) h2
  · rfl

theorem measurable_dpa {a : ℝ} (ha : 0 < a) : Measurable (dp a) := by
  have := measurable_chg 0 (conf_mul_half ha)
  rwa [show (chg 0 hWin (mulChart (a : ℂ)) : HField → HField) = dp a from funext fun ψ => chg_zero _ ψ] at this

theorem line_dp {l r : ℝ} (hl : -2 < l) (hr : -2 < r) {a : ℝ} (ha : 0 < a) : (lineData l r).law.map (dp a) = (lineData l r).law := by
  have hv := N3_2.ordered_adj l r
  have e : (lineData l r).law = (Word.adjacent l r).field 4 := by
    have h1 := congrArg (Measure.map Prod.snd) (P289.line_pair hl hr).2
    have h2 : ((lineData l r).law.map fun h => ((lineData l r).line 4 0 0 h, h)).map Prod.snd = (lineData l r).law :=
      (Measure.map_map (f := fun h => ((lineData l r).line 4 0 0 h, h)) measurable_snd ((P289.line_pair hl hr).1.prodMk measurable_id)).trans Measure.map_id
    rw [h2, N37_3.paired_snd P289.pos4 (P289.lw_ordered l r)] at h1
    rw [S13F.field_congr P289.pos4 hv (P289.lw_ordered l r) (N27_4.paired_eq_of_cum P289.pos4 hv (P289.lw_ordered l r) (P289.lw_cum l r)), ← h1]
  have h := (N72_7Fin.Fpl.graph_dil P289.pos4 hv (inv_pos.2 ha)).1
  have e2 : N61_1.wdil a⁻¹ (Word.adjacent l r) = Word.adjacent l r := by simp [N61_1.wdil, Word.adjacent]
  rw [e2, ← e] at h
  rw [show dp a = InteractingSLE.Sec7.Lemma725RefFull.dilField (inv_pos.2 ha) from funext fun g => (N5_3Fin.dilField_pull ha (inv_pos.2 ha) g).symm]
  exact h

theorem data_dp (s : Side) (n : ℕ) {a : ℝ} (ha : 0 < a) : (beadData s n).law.map (dp a) = (beadData s n).law := by
  have e : (beadData s n).law = (lineData (s.select 0 (-1)) (s.select (-1) 0)).law.map (aff (decide (Even n)) (s.sign * S10.heightGap)) := by
    rw [← inner_law s n, Measure.map_map (measurable_aff _ _) (measurable_aff _ _)]
    exact ((Measure.map_congr (Eventually.of_forall fun ψ => aff_inner s n ψ)).trans Measure.map_id).symm
  have h := line_dp (force_gt (force_left s)) (force_gt (force_right s)) ha
  rw [e, Measure.map_map (measurable_dpa ha) (measurable_aff _ _)]
  conv_rhs => rw [← h]
  rw [Measure.map_map (measurable_aff _ _) (measurable_dpa ha)]
  exact congrArg (fun f => (lineData _ _).law.map f) (funext fun ψ => dp_aff ha _ _ ψ)

theorem const_dp (v : ℝ) {a : ℝ} (ha : 0 < a) : (heights v v).law.map (dp a) = (heights v v).law := by
  have h0 : (beadData .left 1).law.map (dp a) = (beadData .left 1).law := data_dp _ _ ha
  have C := conf_mul_half ha
  have hz : (heights 0 0).law.map (dp a) = (heights 0 0).law := by
    rw [const_law]
    refine P213.map_pullAdd_zero ⟨C.diff, C.maps, C.inj, fun z hz => ?_⟩ N7_1F.hWin_adm
    refine ⟨((a⁻¹ : ℝ) : ℂ) * z, (conf_mul_half (inv_pos.2 ha)).maps hz, ?_⟩
    show ((a : ℝ) : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  have e : (heights v v).law = (heights 0 0).law.map (aff true v) := (aff_law true v 0 0 v v (by simp) (by simp)).symm
  rw [e, Measure.map_map (measurable_dpa ha) (measurable_aff _ _)]
  conv_rhs => rw [← hz]
  rw [Measure.map_map (measurable_aff _ _) (measurable_dpa ha)]
  exact congrArg (fun f => (heights 0 0).law.map f) (funext fun ψ => dp_aff ha _ _ ψ)

/-! ## The mean over ψ -/

/-- The mean of a test over ψ is a function of the surface. -/
theorem mean_dl {F : Duo → ℝ≥0∞} (mF : Measurable F) (hF : DuoInvariant F) {ν : Measure HField} (hν : ∀ a : ℝ, 0 < a → ν.map (dp a) = ν) {a : ℝ} (ha : 0 < a)
    (h : HField) : ∫⁻ ψ, F (dl a h, ψ) ∂ν = ∫⁻ ψ, F (h, ψ) ∂ν := by
  conv_lhs => rw [← hν a ha]
  rw [lintegral_map (f := fun ψ => F (dl a h, ψ)) (mF.comp (measurable_const.prodMk measurable_id)) (measurable_dpa ha)]
  exact lintegral_congr fun ψ => hF (h, ψ) a ha

theorem ker_bead (s : Side) (n : ℕ) {F : Duo → ℝ≥0∞} (mF : Measurable F) (hF : DuoInvariant F) :
    ∀ᵐ p ∂rho 3, ∫⁻ y, F y ∂kd 3 (beadData s n) p = beadKernel s n p F := by
  have h3 : W23 3 := Or.inr rfl
  filter_upwards [ae_ms h3, ae_kb h3 (ae_G h3)] with p hp hG
  rw [← mean_kd 3 (beadData s n) mF]
  unfold beadKernel
  refine Eq.trans (lintegral_congr_ae (hG.mono fun h hh => ?_)) (kb_eq hp.2 _)
  simp only [nrm_eq hh]
  exact mean_dl mF hF (fun a ha => data_dp s n ha) (md_pos hh) h

/-! ## The marked disks -/

/-- `S41.Q3_disk` for functions of the surface. -/
theorem q3_fun {Φ : HField → ℝ≥0∞} (mΦ : Measurable Φ) (hΦ : ∀ a : ℝ, 0 < a → ∀ h, Φ (dl a h) = Φ h) :
    ∫⁻ h, Φ h ∂D2 = ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * ∫⁻ d, Φ (markedField 2 d) ∂S05.J 2 (p.2, p.1) :=
  (P281.Q3_disk_of P149.local_chaos).2.2.2 (Quot.lift (fun p : Dec hWin 0 => Φ p.1) (by rintro p _ ⟨a, ha, rfl⟩; exact (hΦ a ha _).symm))
    fun B hB => (show MeasurableSet ((fun p : Dec hWin 0 => Φ p.1) ⁻¹' B) from (mΦ.comp measurable_fst) hB)

theorem quad_swap {p : ℝ × ℝ} (hp : p ∈ quadrant) : (p.2, p.1) ∈ F04.positiveQuadrant := ⟨hp.2, hp.1⟩

theorem rho_two : rho 2 = (volume.restrict quadrant).withDensity fun p => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) := by
  rw [← map_sl (Or.inl rfl), P281.lens_law P149.local_chaos, withDensity_indicator P281.quadrant_meas]

theorem int_two {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ p, g p ∂rho 2 = ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * g p := by
  rw [rho_two, lintegral_withDensity_eq_lintegral_mul _ P281.weight_meas hg]; rfl

/-- The marked disks are good. -/
theorem marked_G : ∀ᵐ p ∂rho 2, ∀ᵐ d ∂S05.J 2 (p.2, p.1), P281.markedVer 2 d ∈ G0 := by
  have mI : Measurable (G0ᶜ.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator meas_G0.compl
  have h := q3_fun mI fun a ha h => by
    by_cases hh : h ∈ G0
    · rw [indicator_of_notMem (by simpa using (dl_G0 ha).2 hh), indicator_of_notMem (by simpa using hh)]
    · rw [indicator_of_mem (show dl a h ∈ G0ᶜ from fun h' => hh ((dl_G0 ha).1 h')), indicator_of_mem (show h ∈ G0ᶜ from hh)]; rfl
  have h0 : ∫⁻ h, G0ᶜ.indicator (1 : HField → ℝ≥0∞) h ∂D2 = 0 := by
    rw [lintegral_indicator_one meas_G0.compl]; exact ae_iff.1 ae_G2
  have mg := P281.measurable_J (M := fun d => G0ᶜ.indicator (1 : HField → ℝ≥0∞) (P281.markedVer 2 d)) (mI.comp (P281.measurable_markedVer 2))
  have h2 : ∫⁻ p, ∫⁻ d, G0ᶜ.indicator (1 : HField → ℝ≥0∞) (P281.markedVer 2 d) ∂S05.J 2 (p.2, p.1) ∂rho 2 = 0 := by
    rw [int_two mg, ← h0, h]
    refine setLIntegral_congr_fun P281.quadrant_meas fun p hp => ?_
    show _ * _ = _ * _
    congr 1
    exact lintegral_congr_ae ((marked_lens (quad_swap hp)).mono fun d hd => by simp only [hd.1])
  filter_upwards [(lintegral_eq_zero_iff mg).1 h2] with p hp
  have mV := mI.comp (P281.measurable_markedVer 2)
  filter_upwards [(lintegral_eq_zero_iff mV).1 hp] with d hd
  by_contra hn
  have : G0ᶜ.indicator (1 : HField → ℝ≥0∞) (P281.markedVer 2 d) = 0 := hd
  rw [indicator_of_mem (by exact hn)] at this
  exact one_ne_zero this

theorem ker_cell (v : ℝ) {F : Duo → ℝ≥0∞} (mF : Measurable F) (hF : DuoInvariant F) :
    ∀ᵐ p ∂rho 2, ∫⁻ y, F y ∂kd 2 (heights v v) p = cellKernel v p F := by
  have h2 : W23 2 := Or.inl rfl
  have hσ := sigma_rho h2
  let Ψ : HField → ℝ≥0∞ := fun h => ∫⁻ ψ, F (h, ψ) ∂(heights v v).law
  have mΨ : Measurable Ψ := mF.lintegral_prod_right'
  have iΨ : ∀ a : ℝ, 0 < a → ∀ h, Ψ (dl a h) = Ψ h := fun a ha h => mean_dl mF hF (fun a ha => const_dp v ha) ha h
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ x, Ψ x ∂kb 2 p
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ d, Ψ (P281.markedVer 2 d) ∂S05.J 2 (p.2, p.1)
  have mf : Measurable f := (Measure.measurable_lintegral mΨ).comp (kb 2).measurable
  have mg : Measurable g := P281.measurable_J (mΨ.comp (P281.measurable_markedVer 2))
  have key : f =ᵐ[rho 2] g := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite mf mg fun C hC _ => ?_
    let Φ : HField → ℝ≥0∞ := G0.indicator fun h => C.indicator 1 (sideLens 2 h) * Ψ h
    have mΦ : Measurable Φ := (((measurable_one.indicator hC).comp measurable_sl).mul mΨ).indicator meas_G0
    have iΦ : ∀ a : ℝ, 0 < a → ∀ h, Φ (dl a h) = Φ h := fun a ha h => by
      by_cases hh : h ∈ G0
      · have e : sideLens 2 (dl a h) = sideLens 2 h := by unfold sideLens; rw [len_dl hh ha, len_dl hh ha]
        simp only [Φ]
        rw [indicator_of_mem hh, indicator_of_mem ((dl_G0 ha).2 hh), e, iΨ a ha]
      · simp only [Φ]
        rw [indicator_of_notMem hh, indicator_of_notMem fun h' => hh ((dl_G0 ha).1 h')]
    have e1 : ∫⁻ p in C, f p ∂rho 2 = ∫⁻ h, Φ h ∂D2 := by
      show _ = ∫⁻ h, Φ h ∂beadLaw 2 2
      rw [int_rho h2 mΦ, ← lintegral_indicator hC]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_sl h2, ae_kb h2 (ae_G h2)] with p h1 hG
      have : ∫⁻ x, Φ x ∂kb 2 p = ∫⁻ x, C.indicator 1 p * Ψ x ∂kb 2 p := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1, hG] with x a1 a2
        simp only [Φ]; rw [indicator_of_mem a2, a1]
      rw [this, lintegral_const_mul _ mΨ]
      by_cases hp : p ∈ C
      · rw [indicator_of_mem hp, indicator_of_mem hp]; simp [f]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]
    have mM := P281.measurable_J (M := fun d => Φ (P281.markedVer 2 d)) (mΦ.comp (P281.measurable_markedVer 2))
    have e2 : ∫⁻ p in C, g p ∂rho 2 = ∫⁻ p, ∫⁻ d, Φ (P281.markedVer 2 d) ∂S05.J 2 (p.2, p.1) ∂rho 2 := by
      rw [← lintegral_indicator hC]
      have hq : ∀ᵐ p ∂rho 2, p ∈ quadrant := (ae_ms h2).mono fun p hp => hp.1
      refine lintegral_congr_ae ?_
      filter_upwards [marked_G, hq] with p hG hp
      have : ∫⁻ d, Φ (P281.markedVer 2 d) ∂S05.J 2 (p.2, p.1) = ∫⁻ d, C.indicator 1 p * Ψ (P281.markedVer 2 d) ∂S05.J 2 (p.2, p.1) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG, marked_lens (quad_swap hp)] with d a1 a2
        have a3 : sideLens 2 (P281.markedVer 2 d) = p := by rw [← a2.1]; exact a2.2
        simp only [Φ]; rw [indicator_of_mem a1, a3]
      rw [this, lintegral_const_mul _ (show Measurable fun d => Ψ (P281.markedVer 2 d) from mΨ.comp (P281.measurable_markedVer 2))]
      by_cases hp : p ∈ C
      · rw [indicator_of_mem hp, indicator_of_mem hp]; simp [g]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]
    rw [e1, e2, int_two mM, q3_fun mΦ iΦ]
    refine setLIntegral_congr_fun P281.quadrant_meas fun p hp => ?_
    show _ * _ = _ * _
    congr 1
    exact lintegral_congr_ae ((marked_lens (quad_swap hp)).mono fun d hd => by simp only [hd.1])
  filter_upwards [key, ae_kb h2 (ae_G h2), ae_ms h2] with p hp hG hq
  rw [← mean_kd 2 (heights v v) mF]
  refine (lintegral_congr_ae (hG.mono fun h hh => ?_)).trans (hp.trans ?_)
  · show Ψ (nrm h) = Ψ h
    rw [nrm_eq hh, iΨ _ (md_pos hh)]
  · unfold cellKernel
    rw [← const_law]
    exact lintegral_congr_ae ((marked_lens (quad_swap hq.1)).mono fun d hd => by simp only [hd.1]; rfl)

end CriticalFK.P467
