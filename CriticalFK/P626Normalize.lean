import CriticalFK.P467Ker

/-! P626: normalization of a disk together with an independent auxiliary
field. Almost-sure predicates need not be measurable if they are invariant
under positive dilations. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P626
open P467 S44

theorem nrmD_law {M ν : Measure HField} [SFinite M] [SFinite ν]
    (hM : ∀ᵐ h ∂M, h ∈ G0)
    (hν : ∀ a : ℝ, 0 < a → ν.map (dp a) = ν) :
    (M.prod ν).map nrmD = (M.map nrm).prod ν := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF measurable_nrmD, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' measurable_nrm]
  refine (lintegral_prod (fun x => F (nrmD x))
    (hF.comp measurable_nrmD).aemeasurable).trans
    (lintegral_congr_ae (hM.mono fun h hh => ?_))
  have mf : Measurable fun ψ : HField => F (nrm h, ψ) :=
    hF.comp (measurable_const.prodMk measurable_id)
  show ∫⁻ ψ, F (nrmD (h, ψ)) ∂ν = ∫⁻ ψ, F (nrm h, ψ) ∂ν
  conv_rhs => rw [← hν (md h) (md_pos hh),
    lintegral_map mf (measurable_dpa (md_pos hh))]
  exact lintegral_congr fun ψ => by rw [nrmD_eq hh, nrm_eq hh]; rfl

/-- Transfer an invariant full event, even when its defining predicate is
not Borel. The measurable map is the field-dependent normalization. -/
theorem ae_normalized {M ν : Measure HField} [SFinite M] [SFinite ν]
    (hM : ∀ᵐ h ∂M, h ∈ G0)
    (hν : ∀ a : ℝ, 0 < a → ν.map (dp a) = ν)
    {P : Duo → Prop} (hP : ∀ x a, 0 < a → P x → P (dd a x))
    (hp : ∀ᵐ x ∂M.prod ν, P x) :
    ∀ᵐ x ∂(M.map nrm).prod ν, P x := by
  rw [← nrmD_law hM hν]
  apply S34J1.ae_map' measurable_nrmD
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hM, hp] with x hx hpx
  rw [nrmD_eq hx]
  exact hP x _ (md_pos hx) hpx

theorem ae_normalized_disk {P : Duo → Prop}
    (hP : ∀ x a, 0 < a → P x → P (dd a x))
    (hp : ∀ᵐ x ∂duoLaw, P x) :
    ∀ᵐ x ∂(S41.D2.map nrm).prod (gffLaw hWin (fun _ => 0)), P x := by
  apply ae_normalized ae_G2 (fun a ha => ?_) hP hp
  simpa only [const_law] using const_dp 0 ha

end CriticalFK.P626

#print axioms CriticalFK.P626.nrmD_law
#print axioms CriticalFK.P626.ae_normalized_disk
