import CriticalFK.P126CovB
import CriticalFK.P126Joint
import MoT.S05M6

/-! A measurable family of conformal maps which does not depend on the field: the comparison holds on a
measurable set of pairs (map, field), of full measure for each map. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2

theorem cont_logderiv {φ : ℂ → ℂ} {V U : Window} (hφ : Conf φ V U) (w : ℝ) :
    ContinuousOn (fun z => w * Real.log ‖deriv φ z‖) (points V) :=
  continuousOn_const.mul (((hφ.diff.deriv V.isOpen).continuousOn.norm).log fun _ hz => norm_ne_zero_iff.2 (hφ.deriv_ne hz))

theorem meas_proxy (hV : LocalVersion localProxy) (U : Window) (x y : ℂ) : Measurable fun h : Fld U => localProxy U h x y :=
  (measurable_pi_iff.1 (measurable_pi_iff.1 (hV.1 U).1 x) y)

theorem as_fam (hN : NormalizedProxy proxy) (hV : LocalVersion localProxy) {C U : Window} (hc : IsConnected (points C))
    (hcU : IsConnected (points U)) (γ : ℝ) {Q Ω : Type} [MeasurableSpace Q] [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Fld U}
    (hh : Measurable h) (H : LocGFF U (P.map h)) {Φ : Q → ℂ → ℂ} (hΦ : ∀ q, Conf (Φ q) C U)
    (hm : ∀ z ∈ points C, Measurable fun q => Φ q z) :
    ∃ M : Set (Q × Ω), MeasurableSet M ∧ (∀ q, ∀ᵐ ω ∂P, (q, ω) ∈ M) ∧
      ∀ q ω, (q, ω) ∈ M → InteriorMetric (points U) (localProxy U (h ω)) →
        Cmp (points C) (localProxy C (chg γ C (Φ q) (h ω))) (fun x y => localProxy U (h ω) (Φ q x) (Φ q y))
          fun x => chargeWeight γ * Real.log ‖deriv (Φ q) x‖ := by
  obtain ⟨J, hJ, hJe⟩ := exists_joint (meas_proxy hV U) hcU.nonempty
  have hchg : Measurable fun r : Q × Ω => chg γ C (Φ r.1) (h r.2) :=
    (S05M6.measurable_chg_family γ hΦ hm).comp ((hh.comp measurable_snd).prodMk measurable_fst)
  have hJ' : ∀ q ω, InteriorMetric (points U) (localProxy U (h ω)) → ∀ x ∈ points C, ∀ y ∈ points C,
      J (h ω) (Φ q x) (Φ q y) = localProxy U (h ω) (Φ q x) (Φ q y) := fun q ω hI x hx y hy =>
    hJe _ hI.2.2.2.2.1 _ ((hΦ q).maps hx) _ ((hΦ q).maps hy)
  refine ⟨{r | Cmp (points C) (localProxy C (chg γ C (Φ r.1) (h r.2))) (fun x y => J (h r.2) (Φ r.1 x) (Φ r.1 y))
      fun x => chargeWeight γ * Real.log ‖deriv (Φ r.1) x‖}, ?_, fun q => ?_, fun q ω hM hI => ?_⟩
  · refine meas_cmp (fun x _ y _ => (meas_proxy hV C x y).comp hchg) (fun x hx y hy => ?_) fun x hx => ?_
    · exact hJ.comp ((hh.comp measurable_snd).prodMk (((hm x hx).comp measurable_fst).prodMk ((hm y hy).comp measurable_fst)))
    · exact ((Real.measurable_log.comp ((S05M6.measurable_deriv (fun q => (hΦ q).diff) hm hx).norm)).const_mul _).comp measurable_fst
  · filter_upwards [ae_of_ae_map hh.aemeasurable (fixed_map hN hV (hΦ q) γ H), ae_of_ae_map hh.aemeasurable (hV.2.1 U _ H hcU),
      ae_of_ae_map hh.aemeasurable (ae_of_ae_map (measurable_chg γ (hΦ q)).aemeasurable (hV.2.1 C _ (locGFF_chg γ (hΦ q) H) hc))]
      with ω h1 h2 h3
    refine cmp_congr (fun _ _ _ _ => rfl) (fun x hx y hy => (hJ' q ω h2 x hx y hy).symm) (fun _ _ => rfl)
      (cmp_of_near C.isOpen (cont_logderiv (hΦ q) _) (B := fun x y => localProxy U (h ω) (Φ q x) (Φ q y)) fun z hz => ?_)
    exact pt_of_len h3 h2 (hΦ q) hz (h1 z hz)
  · exact cmp_congr (fun _ _ _ _ => rfl) (hJ' q ω hI) (fun _ _ => rfl) hM

end CriticalFK.P126
