import CriticalFK.P209Glue

/-! P209: for almost every pair of a wall and its parent the cut layer is the asymmetric two-valued set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

theorem yr_iff {J : AuxiliaryField} (hJ : Nice J) {θ : Prm} {φ : PlaneTest} {B : Set (Wall × Layer)} {n : ℕ} :
    (J, n) ∈ YR (Rel θ φ B) ↔ (J, n) ∈ Yy θ ∧ tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s (canon (wl false (J, n)))) ∧
      (canon (wl false (J, n)), LD θ (J, n)) ∈ B := by
  constructor
  · rintro ⟨m, hm⟩
    have hv := valid_of (hJ.valid false) hm.1.occF
    exact ⟨⟨m, hm.1⟩, by rw [sw_canon hv]; exact hm.2.1, by rw [LD_eq hJ hm.1]; exact hm.2.2⟩
  · rintro ⟨⟨m, hm⟩, h2, h3⟩
    have hv := valid_of (hJ.valid false) hm.occF
    exact ⟨m, hm, by rw [← sw_canon hv]; exact h2, by rw [← LD_eq hJ hm]; exact h3⟩

/-- What a good pair gives for the wall and the layer. -/
def Lay (θ : Prm) (y : Wall × Layer) : Prop :=
  y.1.Valid ∧ pole ∉ y.1.loop.trace ∧ (∃ j : ℤ, cc θ = y.1.datum θ.s + (2 * j + 1) * heightGap) ∧
    ValidLayer (sideWindow y.1 θ.s) y.2 ∧ volume (y.2.trace ∩ points (sideWindow y.1 θ.s)) = 0 ∧
    IsConnected (y.2.trace ∪ (points (sideWindow y.1 θ.s))ᶜ) ∧
    ∀ n, CellIndex (sideWindow y.1 θ.s) y.2 n → y.2.label n = cc θ - 2 * heightGap ∨ y.2.label n = cc θ + 2 * heightGap

theorem lay_ok {J : AuxiliaryField} (hJ : Nice J) {θ : Prm} {n m : ℕ} (h : Rl θ J n m) :
    Lay θ (canon (wl false (J, n)), LD θ (J, n)) := by
  have hv := valid_of (hJ.valid false) h.occF
  have e : sideWindow (canon (wl false (J, n))) θ.s = sideWindow (wl false (J, n)) θ.s := by
    rw [← sw_eq (canon_valid hv), sw_canon hv]
  have hp : pole ∉ (canon (wl false (J, n))).loop.trace := hJ.noPole false (wl false (J, n)) h.occF
  refine ⟨canon_valid hv, hp, cc_odd hJ h, ?_⟩
  show ValidLayer (sideWindow (canon (wl false (J, n))) θ.s) (LD θ (J, n)) ∧ _
  simp only [e, LD_eq hJ h]
  refine ⟨ld_valid hJ h.occF h.occT h.enc, ld_null hJ h.occF h.occT h.enc, ld_conn hJ h.occF h.occT h.enc, fun i hi => ?_⟩
  have h1 := ld_label hJ h.occF h.occT h.enc hi
  rw [h.gap] at h1
  have h2 : (wl true (J, m)).datum θ.t + θ.κ = cc θ := by unfold cc Wall.datum; rw [h.level]
  rwa [h2] at h1

theorem LP_vl {W : Wall} (hW : W.Valid) (s : Side) (A : Layer) (φ : PlaneTest) :
    LP s φ (W, A) = vl (sideWindow W s) A φ := by unfold LP vl; simp only [sw_eq hW]

theorem LP_one {W : Wall} (hW : W.Valid) {s : Side} (A : Layer) {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)) : ‖LP s φ (W, A)‖ ≤ 1 := by
  rw [LP_vl hW]
  rw [sw_eq hW] at hφ
  exact vl_norm (sideWindow_adm hW s) A (⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩ : Test _)

theorem LB_one {W : Wall} (hW : W.Valid) {s : Side} {φ : PlaneTest}
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ points (sw s W)) : ‖LB s φ W‖ ≤ 1 := by
  rw [sw_eq hW] at hφ
  unfold LB
  refine norm_charGaussian_le _ ?_
  rw [sw_eq hW]
  exact P201.Adm.gv_nonneg (sideWindow_adm hW s) le_rfl (⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩ : Test _)

section
variable (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) {G : Set AuxiliaryField} (hG : Gd G) {θ : Prm}
  (hf : MeasurableSet θ.Ef) (ht : MeasurableSet θ.Et)
  (hff : cam false (Prod.snd ⁻¹' (canon ⁻¹' θ.Ef)) < ∞) (htf : cam true (Prod.snd ⁻¹' (canon ⁻¹' θ.Et)) < ∞)
include ha hb hh hG hf ht hff htf

/-- The two integral identities on the pairs. -/
theorem two_ids (φ : PlaneTest) {B : Set (Wall × Layer)} (hB : MeasurableSet B) :
    ∫ x in (fun x => (canon (wl false x), LD θ x)) ⁻¹' (B ∩ {y | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s y.1)}),
        cis (lf false x φ) ∂ct.restrict (Yy θ) =
      ∫ x in (fun x => (canon (wl false x), LD θ x)) ⁻¹' (B ∩ {y | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s y.1)}),
        cap (LP θ.s φ (canon (wl false x), LD θ x)) ∂ct.restrict (Yy θ) := by
  have hGct : ∀ᵐ x ∂ct, x.1 ∈ G := ae_ct.2 (hG.ae.mono fun J hJ _ => hJ)
  have hY := null_yy hb hh hG hf ht
  have hq : AEMeasurable (fun x => (canon (wl false x), LD θ x)) (ct.restrict (Yy θ)) :=
    (measurable_canon.comp (measurable_wl hh false)).aemeasurable.prodMk (aem_LD ha hb hh hG hf ht)
  have hS : MeasurableSet {y : Wall × Layer | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s y.1)} :=
    measurable_fst (measurableSet_sub_sw θ.s φ.hasCompactSupport.isCompact)
  have hT := hq.nullMeasurableSet_preimage (hB.inter hS)
  have e : (ct.restrict (Yy θ)).restrict ((fun x => (canon (wl false x), LD θ x)) ⁻¹'
      (B ∩ {y | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s y.1)})) = ct.restrict (YR (Rel θ φ B)) := by
    rw [Measure.restrict_restrict₀ hT]
    refine Measure.restrict_congr_set (eventuallyEqSet_iff.2 (hGct.mono ?_))
    rintro ⟨J, n⟩ hJ
    rw [yr_iff (hG.nice J hJ)]
    exact ⟨fun h => ⟨h.2, h.1.2, h.1.1⟩, fun h => ⟨⟨h.2.2, h.2.1⟩, h.1⟩⟩
  rw [e, swap_id ha hb hh hG hf ht hff htf φ hB]
  have hYm := null_yr (R := Rel θ φ B) (null_rel ha hb hh hG hf ht φ hB)
  refine integral_congr_ae ((ae_restrict_iff'₀ hYm).2 (hGct.mono ?_))
  rintro ⟨J, n⟩ hJ hx
  have hx' := (yr_iff (hG.nice J hJ)).1 hx
  obtain ⟨m, hm⟩ := hx'.1
  exact (cap_eq (LP_one (canon_valid (valid_of ((hG.nice J hJ).valid false) hm.occF)) _ hx'.2.1)).symm

theorem base_id2 (φ : PlaneTest) {C : Set Wall} (hC : MeasurableSet C) :
    ∫ x in (fun x => canon (wl false x)) ⁻¹' (C ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s W)}),
        cap (LP θ.s φ (canon (wl false x), LD θ x)) ∂ct.restrict (Yy θ) =
      ∫ x in (fun x => canon (wl false x)) ⁻¹' (C ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s W)}),
        cap (LB θ.s φ (canon (wl false x))) ∂ct.restrict (Yy θ) := by
  have h1 := two_ids ha hb hh hG hf ht hff htf φ (B := Prod.fst ⁻¹' C) (measurable_fst hC)
  refine Eq.trans h1.symm ?_
  have hGct : ∀ᵐ x ∂ct, x.1 ∈ G := ae_ct.2 (hG.ae.mono fun J hJ _ => hJ)
  have hS := measurableSet_sub_sw θ.s (φ.hasCompactSupport.isCompact)
  have hT : MeasurableSet ((fun x => canon (wl false x)) ⁻¹' (C ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s W)})) :=
    (measurable_canon.comp (measurable_wl hh false)) (hC.inter hS)
  have hA := measurableSet_az hh false hf θ.s φ
  have hY := null_yy hb hh hG hf ht
  have hCn : MeasurableSet {x | canon (wl false x) ∈ C} := (measurable_canon.comp (measurable_wl hh false)) hC
  have e : (ct.restrict (Yy θ)).restrict ((fun x => canon (wl false x)) ⁻¹'
      (C ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s W)})) =
      ct.restrict (Az false θ.Ef θ.s φ ∩ (Yy θ ∩ {x | canon (wl false x) ∈ C})) := by
    rw [Measure.restrict_restrict hT]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      obtain ⟨m, hm⟩ := id h4
      exact ⟨⟨hm.onF, hm.inF, h3⟩, h4, h2⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨⟨h4, h2.2.2⟩, h3⟩
  have h2 := base_exhaust hb hh hG hf ht hff φ hC
  show ∫ x, cis (lf false x φ) ∂((ct.restrict (Yy θ)).restrict ((fun x => canon (wl false x)) ⁻¹'
      (C ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sw θ.s W)}))) = _
  rw [e, h2]
  refine integral_congr_ae ((ae_restrict_iff'₀ (hA.nullMeasurableSet.inter (hY.inter hCn.nullMeasurableSet))).2
    (hGct.mono ?_))
  rintro ⟨J, n⟩ hJ ⟨hx, -, -⟩
  exact (cap_eq (LB_one (canon_valid (valid_of ((hG.nice J hJ).valid false) ⟨n, on_occurs hx.1⟩)) hx.2.2)).symm

/-- **The pairs.** -/
theorem disint : ∀ᵐ x ∂ct.restrict (Yy θ), Fin' θ ((canon (wl false x), LD θ x), lf false x) := by
  set m := ct.restrict (Yy θ) with hm
  have : IsFiniteMeasure m := ⟨by rw [hm, Measure.restrict_apply_univ]; exact yy_mass ha hb hh hG hf ht hff⟩
  have hGct : ∀ᵐ x ∂ct, x.1 ∈ G := ae_ct.2 (hG.ae.mono fun J hJ _ => hJ)
  have hY := null_yy hb hh hG hf ht
  have := P223.layer_standardBorel
  have := P206.wall_standardBorel
  have := P206.auxiliary_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty PlaneField := ⟨0⟩
  have : Nonempty (AuxiliaryField × ℕ) := ⟨(reduceField commonPeriod 0, 0)⟩
  have hw : AEMeasurable (fun x => canon (wl false x)) m := (measurable_canon.comp (measurable_wl hh false)).aemeasurable
  have hA : AEMeasurable (LD θ) m := aem_LD ha hb hh hG hf ht
  have hq : AEMeasurable (fun x => (canon (wl false x), LD θ x)) m := hw.prodMk hA
  have hk : AEMeasurable (lf false) m := (lf_aem hb hh false).mono_measure
    (Measure.restrict_mono_set _ fun x hx => hx.elim fun _ h => h.onF)
  let κ₁ : Kernel Wall Layer := condDistrib (LD θ) (fun x => canon (wl false x)) m
  let κ₂ : Kernel (Wall × Layer) PlaneField := condDistrib (lf false) (fun x => (canon (wl false x), LD θ x)) m
  have j1 : m.map (fun x => canon (wl false x)) ⊗ₘ κ₁ = m.map fun x => (canon (wl false x), LD θ x) :=
    compProd_map_condDistrib hw hA
  have j2 : (m.map fun x => (canon (wl false x), LD θ x)) ⊗ₘ κ₂ =
      m.map fun x => ((canon (wl false x), LD θ x), lf false x) := compProd_map_condDistrib hq hk
  -- the layer
  have f1 : ∀ᵐ x ∂m, Lay θ (canon (wl false x), LD θ x) := by
    refine (ae_restrict_iff'₀ hY).2 (hGct.mono ?_)
    rintro ⟨J, n⟩ hJ ⟨i, hi⟩
    exact lay_ok (hG.nice J hJ) hi
  have f2 : ∀ᵐ W ∂m.map (fun x => canon (wl false x)), ∀ᵐ A ∂κ₁ W, Lay θ (W, A) := by
    have h1 := ae_map_aem hq f1
    rw [← j1] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have f0 : ∀ᵐ W ∂m.map (fun x => canon (wl false x)), W.Valid ∧ pole ∉ W.loop.trace ∧
      ∃ j : ℤ, cc θ = W.datum θ.s + (2 * j + 1) * heightGap :=
    ae_map_aem (f := fun x => canon (wl false x)) hw (f1.mono fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
  -- the characters
  have g2 : ∀ᵐ W ∂m.map (fun x => canon (wl false x)), ∀ᵐ A ∂κ₁ W, ∀ (F : Finset (ℕ × ℕ)) (j : ℕ × ℕ),
      tsupport (τ F j : ℂ → ℝ) ⊆ points (sw θ.s W) → ∫ k, cis (k (τ F j)) ∂κ₂ (W, A) = cap (LP θ.s (τ F j) (W, A)) := by
    have h1 : ∀ᵐ y ∂m.map (fun x => (canon (wl false x), LD θ x)), ∀ (F : Finset (ℕ × ℕ)) (j : ℕ × ℕ),
        y ∈ {y : Wall × Layer | tsupport (τ F j : ℂ → ℝ) ⊆ points (sw θ.s y.1)} →
        ∫ k, cis (k (τ F j)) ∂κ₂ y = cap (LP θ.s (τ F j) y) := by
      refine ae_all_iff.2 fun F => ae_all_iff.2 fun j => ?_
      exact cond_id hq hk (c := fun p => cis (p.2 (τ F j)))
        (Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply _).comp measurable_snd))
        (fun p => (norm_cis _).le) (F := fun y => cap (LP θ.s (τ F j) y)) (measurable_cap.comp (measurable_LP _ _))
        (fun y => norm_cap _) (measurable_fst (measurableSet_sub_sw θ.s (τ F j).hasCompactSupport.isCompact))
        fun B hB => two_ids ha hb hh hG hf ht hff htf (τ F j) hB
    rw [← j1] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have g1 : ∀ᵐ W ∂m.map (fun x => canon (wl false x)), ∀ (F : Finset (ℕ × ℕ)) (j : ℕ × ℕ),
      W ∈ {W : Wall | tsupport (τ F j : ℂ → ℝ) ⊆ points (sw θ.s W)} →
      ∫ A, cap (LP θ.s (τ F j) (W, A)) ∂κ₁ W = cap (LB θ.s (τ F j) W) := by
    refine ae_all_iff.2 fun F => ae_all_iff.2 fun j => ?_
    exact cond_id hw hA (c := fun p => cap (LP θ.s (τ F j) p)) (measurable_cap.comp (measurable_LP _ _))
      (fun p => norm_cap _) (F := fun y => cap (LB θ.s (τ F j) y)) (measurable_cap.comp (measurable_LB _ _))
      (fun y => norm_cap _) (measurableSet_sub_sw θ.s (τ F j).hasCompactSupport.isCompact)
      fun B hB => base_id2 ha hb hh hG hf ht hff htf (τ F j) hB
  -- the asymmetric set
  have main : ∀ᵐ W ∂m.map (fun x => canon (wl false x)), ∀ᵐ A ∂κ₁ W, ∀ᵐ k ∂κ₂ (W, A), Fin' θ ((W, A), k) := by
    filter_upwards [f0, f2, g1, g2] with W ⟨hW, hp, hodd⟩ hL h1 h2
    have hD := side_dirichlet hW hp θ.s
    have hC : Cpl (sideWindow W θ.s) (W.datum θ.s) (cc θ) (κ₁ W) (κ₂.comap (Prod.mk W) measurable_prodMk_left) := by
      refine ⟨hL.mono fun A h => h.2.2.2, h2.mono fun A h F j hs => ?_, fun F j hs => ?_⟩
      · have hs' : tsupport (τ F j : ℂ → ℝ) ⊆ points (sw θ.s W) := by rw [sw_eq hW]; exact hs
        rw [Kernel.comap_apply, h F j hs', cap_eq (LP_one hW A hs'), LP_vl hW]
      · have hs' : tsupport (τ F j : ℂ → ℝ) ⊆ points (sw θ.s W) := by rw [sw_eq hW]; exact hs
        have h3 := h1 F j hs'
        rw [cap_eq (LB_one hW hs')] at h3
        have h4 : ∀ A, cap (LP θ.s (τ F j) (W, A)) = vl (sideWindow W θ.s) A (τ F j) := fun A => by
          rw [cap_eq (LP_one hW A hs'), LP_vl hW]
        simp only [h4] at h3
        rw [h3]; unfold LB; rw [sw_eq hW]
    obtain ⟨σ, hσ, h3, h4⟩ := cpl_unique ha hD (sideWindow_nonempty hW θ.s) hC hodd
    refine h4.mono fun A hA => ?_
    rw [Kernel.comap_apply] at hA
    refine hA.mono fun k hk => ⟨σ, hσ, h3, ?_⟩
    show A.trace = (asy (sw θ.s W) (W.datum θ.s) σ (restrictField (sw θ.s W) k)).trace
    rw [sw_eq hW]; exact hk
  have hFm := measurableSet_fin ha θ
  have hPm : MeasurableSet {y : Wall × Layer | ∀ᵐ k ∂κ₂ y, Fin' θ (y, k)} := by
    have h1 := Kernel.measurable_kernel_prodMk_left (κ := κ₂) hFm.compl
    exact measurableSet_eq_fun h1 measurable_const
  have h1 := Measure.ae_compProd_of_ae_ae hPm main
  rw [j1] at h1
  have h2 := Measure.ae_compProd_of_ae_ae hFm h1
  rw [j2] at h2
  exact ae_of_ae_map (hq.prodMk hk) h2
end

end CriticalFK.P209
