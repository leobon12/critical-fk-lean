import CriticalFK.P155Rough
import CriticalFK.P126Pullback

/-! P155, part 8: the change of coordinates for a random conformal map which is independent of the ROUGH part of the field only. The
map is fixed first: given the map the field is still a local free field, and the rule for one fixed map applies. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P155
open CriticalFK.S06 CriticalFK.P126 MoT.Anc MoT.S03S2

/-- One Borel set of pairs (map, field) which has full measure for every map and every law of the class. -/
theorem fam (hN : NormalizedProxy proxy) (hV : LocalVersion localProxy) {C U : Window} (hc : IsConnected (points C))
    (hcU : IsConnected (points U)) (γ : ℝ) {Q : Type} [MeasurableSpace Q] {Φ : Q → ℂ → ℂ} (hΦ : ∀ q, Conf (Φ q) C U)
    (hm : ∀ z ∈ points C, Measurable fun q => Φ q z) :
    ∃ M : Set (Q × Fld U), MeasurableSet M ∧ (∀ q (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, (q, h) ∈ M) ∧
      ∀ q h, (q, h) ∈ M → InteriorMetric (points U) (localProxy U h) →
        Cmp (points C) (localProxy C (chg γ C (Φ q) h)) (fun x y => localProxy U h (Φ q x) (Φ q y))
          fun x => chargeWeight γ * Real.log ‖deriv (Φ q) x‖ := by
  obtain ⟨J, hJ, hJe⟩ := exists_joint (meas_proxy hV U) hcU.nonempty
  have hchg : Measurable fun r : Q × Fld U => chg γ C (Φ r.1) r.2 := (S05M6.measurable_chg_family γ hΦ hm).comp measurable_swap
  have hJ' : ∀ q h, InteriorMetric (points U) (localProxy U h) → ∀ x ∈ points C, ∀ y ∈ points C,
      J h (Φ q x) (Φ q y) = localProxy U h (Φ q x) (Φ q y) := fun q h hI x hx y hy =>
    hJe _ hI.2.2.2.2.1 _ ((hΦ q).maps hx) _ ((hΦ q).maps hy)
  refine ⟨{r | Cmp (points C) (localProxy C (chg γ C (Φ r.1) r.2)) (fun x y => J r.2 (Φ r.1 x) (Φ r.1 y))
      fun x => chargeWeight γ * Real.log ‖deriv (Φ r.1) x‖}, ?_, fun q μ H => ?_, fun q h hM hI => ?_⟩
  · refine meas_cmp (fun x _ y _ => (meas_proxy hV C x y).comp hchg) (fun x hx y hy => ?_) fun x hx => ?_
    · exact hJ.comp (measurable_snd.prodMk (((hm x hx).comp measurable_fst).prodMk ((hm y hy).comp measurable_fst)))
    · exact ((Real.measurable_log.comp ((S05M6.measurable_deriv (fun q => (hΦ q).diff) hm hx).norm)).const_mul _).comp measurable_fst
  · filter_upwards [fixed_map hN hV (hΦ q) γ H, hV.2.1 U _ H hcU,
      ae_of_ae_map (measurable_chg γ (hΦ q)).aemeasurable (hV.2.1 C _ (locGFF_chg γ (hΦ q) H) hc)] with h h1 h2 h3
    refine cmp_congr (fun _ _ _ _ => rfl) (fun x hx y hy => (hJ' q h h2 x hx y hy).symm) (fun _ _ => rfl)
      (cmp_of_near C.isOpen (cont_logderiv (hΦ q) _) (B := fun x y => localProxy U h (Φ q x) (Φ q y)) fun z hz => ?_)
    exact pt_of_len h3 h2 (hΦ q) hz (h1 z hz)
  · exact cmp_congr (fun _ _ _ _ => rfl) (hJ' q h hI) (fun _ _ => rfl) hM

/-- **The rule for a map which does not see the rough part.** -/
theorem cond_rule (hN : NormalizedProxy proxy) (hV : LocalVersion localProxy) {C U : Window} (hc : IsConnected (points C))
    (hcU : IsConnected (points U)) (γ : ℝ) {Q : Type} [MeasurableSpace Q] {Φ : Q → ℂ → ℂ} (hΦ : ∀ q, Conf (Φ q) C U)
    (hm : ∀ z ∈ points C, Measurable fun q => Φ q z) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X ζ : Ω → Fld U} (mX : Measurable X) (mζ : Measurable ζ) (hζ : LocGFF U (P.map ζ))
    (hX : ∀ᵐ o ∂P, ∃ v : ℂ → ℝ, ContinuousOn v (points U) ∧ X o = ζ o + regular U v) {θ : Ω → Q} (mθ : Measurable θ)
    (hi : IndepFun θ ζ P) (h1 : ∀ᵐ o ∂P, InteriorMetric (points U) (localProxy U (X o)))
    (h2 : ∀ᵐ o ∂P, InteriorMetric (points C) (localProxy C (chg γ C (Φ (θ o)) (X o)))) :
    ∀ᵐ o ∂P, Goal γ C U (chg γ C (Φ (θ o)) (X o)) (X o) (Φ (θ o)) := by
  obtain ⟨M, hM, hMf, hMg⟩ := fam hN hV hc hcU γ hΦ hm
  have : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have mp : Measurable fun o => (ζ o, X o) := mζ.prodMk mX
  let κ : Kernel Q (Fld U × Fld U) := condDistrib (fun o => (ζ o, X o)) θ P
  have hd : P.map (fun o => (θ o, (ζ o, X o))) = P.map θ ⊗ₘ κ := (compProd_map_condDistrib mθ.aemeasurable mp.aemeasurable).symm
  have e1 : ∀ᵐ q ∂P.map θ, (κ q).map Prod.fst = P.map ζ := by
    have a1 := condDistrib_comp (μ := P) (X := θ) (Y := fun o => (ζ o, X o)) mθ.aemeasurable mp.aemeasurable measurable_fst
    have a2 : condDistrib ζ θ P =ᵐ[P.map θ] Kernel.const Q (P.map ζ) := by
      have : IsProbabilityMeasure (P.map ζ) := (Measure.isProbabilityMeasure_map_iff mζ.aemeasurable).2 inferInstance
      refine condDistrib_ae_eq_of_measure_eq_compProd mθ.aemeasurable mζ.aemeasurable ?_
      rw [Measure.compProd_const]
      exact (indepFun_iff_map_prod_eq_prod_map_map mθ.aemeasurable mζ.aemeasurable).1 hi
    filter_upwards [a1, a2] with q b1 b2
    rw [← Kernel.map_apply _ measurable_fst, ← b1]
    exact b2
  have : LocallyCompactSpace (points U) := U.isOpen.locallyCompactSpace
  obtain ⟨Ψ, mΨ, hΨ⟩ := diff_reg U
  have mD : MeasurableSet {r : Q × (Fld U × Fld U) | r.2.2 = r.2.1 + regular U (fromC (Ψ (r.2.2 - r.2.1)))} := by
    refine measurableSet_eq_fun measurable_snd.snd (meas_add measurable_snd.fst ?_)
    exact (meas_reg_fromC (A := points U) U.isOpen.measurableSet subset_rfl).comp (mΨ.comp (meas_sub measurable_snd.snd measurable_snd.fst))
  have mθp : Measurable fun o => (θ o, (ζ o, X o)) := mθ.prodMk mp
  have e2 : ∀ᵐ q ∂P.map θ, ∀ᵐ r ∂κ q, r.2 = r.1 + regular U (fromC (Ψ (r.2 - r.1))) := by
    refine Measure.ae_ae_of_ae_compProd (p := fun r : Q × (Fld U × Fld U) => r.2.2 = r.2.1 + regular U (fromC (Ψ (r.2.2 - r.2.1)))) ?_
    rw [← hd]
    refine (ae_map_iff mθp.aemeasurable mD).2 ?_
    filter_upwards [hX] with o ⟨v, hv, h⟩ using hΨ _ _ v hv h
  have mM : MeasurableSet {r : Q × (Fld U × Fld U) | (r.1, r.2.2) ∈ M} := (measurable_fst.prodMk measurable_snd.snd) hM
  have e3 : ∀ᵐ r ∂P.map fun o => (θ o, (ζ o, X o)), (r.1, r.2.2) ∈ M := by
    rw [hd]
    refine (Measure.ae_compProd_iff mM).2 ?_
    filter_upwards [e1, e2] with q b1 b2
    have b3 : LocGFF U ((κ q).map Prod.snd) := by
      refine loc_of_diff measurable_snd measurable_fst (b1 ▸ hζ) ?_
      filter_upwards [b2] with r hr using ⟨_, fromC_cont _, hr⟩
    exact ae_of_ae_map measurable_snd.aemeasurable (hMf q _ b3)
  filter_upwards [ae_of_ae_map mθp.aemeasurable e3, h1, h2] with o g1 g2 g3 z hz
  have cF := cont_pair g2.2.2.2.2.1 (hΦ (θ o)).diff.continuousOn (hΦ (θ o)).maps
  have N := near_of_cmp C.isOpen (cont_logderiv (hΦ (θ o)) _) g3.2.2.2.2.1 cF (hMg _ _ g1 g2) z hz
  refine (len_of_pt N).congr one_pos fun p a c _ _ _ => ⟨rfl, ?_⟩
  exact length_congr fun _ _ _ _ _ => rfl

end CriticalFK.P155
