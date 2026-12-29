import AlmostSureLFPP.Proofs
import AlmostSureLFPP.RulMain
import AlmostSureLFPP.SqcMain
import CriticalFK.P02LocalKernel
import SupercriticalLQGUniqueness.Implementation.WeakLQGMetric_unique

/-! Universal locality from the local LFPP reconstruction. The functional is
chosen before the field law, including arbitrary random continuous additions. -/
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLQGMetric (IsNormalizedLGF addFun)
open AlmostSureLFPP AlmostSureLFPP.Skel
open scoped ENNReal
namespace CriticalFK.P02

theorem normalized_universal_factor {ψ : ℝ} (hψ : 0 < ψ)
    (ϱ : Mollifier 2) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √(2 : ℕ)))
    (E : DGMetric)
    (hE : SupercriticalLQGUniqueness.IsStrongLQGMetric ⟨ψ, hψ⟩ (lfppCharge ψ ϱ a) E)
    (hn : IsNormalized a (ofPlane E)) (U : IGBlueprint.Window) :
    ∃ F : IGBlueprint.Fld U → U × U → ℝ≥0∞, Measurable F ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
        ∀ᵐ ω ∂P, (E (h ω)).internal U = F (LQGMetric.restrictTo U (h ω)) := by
  have hD : IsLQGMetric ψ (lfppCharge ψ ϱ a) (ofPlane E) := .plane hψ hE
  obtain ⟨ρ, hρ⟩ := exists_support ϱ
  obtain ⟨dir, hdir⟩ := Dir.main_g 2 le_rfl none
  let κ : ℕ → Mollifier 2 := fun _ => ϱ
  let v : ℕ → ℝ := fun n => n
  let b : ℕ → ℝ := fun n => aEps ψ ϱ a (dep (v n))
  have hv : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Rul.Scl κ (fun _ => ρ) v := ⟨fun _ => hρ, by
    simpa using (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (tendsto_neg_atTop_atBot.comp hv) |>.const_mul ρ⟩
  have hgood : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → Distribution 2), IsNormalizedLGF h P →
      ∀ᵐ ω ∂P, Rul.Good ψ 1 κ v b dir (ofPlane E) (ofPlane E) (h ω) := by
    intro Ω _ P _ h hh
    have hc : ConvAS P ψ (fun ε ω => nfld ψ (aEps ψ ϱ a ε)
        ((World.field h hh).cut (some ϱ) ε ω)) (fun ω => ofPlane E (h ω)) := by
      have H := (Proofs.lfpp_tendsto_ae le_rfl hψ ϱ ha ha').2.2.2
        (ofPlane E) hD hn P h hh
      simpa only [ConvAS, World.cut, Dir.lfppDist_nfld hψ (ST.aEps_pos le_rfl ψ ϱ ha ha' _),
        mollifiedField, ContinuousMap.coe_mk,
        ENNReal.ofReal_inv_of_pos (ST.aEps_pos le_rfl ψ ϱ ha ha' _)] using H
    have hw := (Dir.main 2 le_rfl none dir hdir ψ _ _ hD P
      (.field h hh) rfl (some ϱ) ρ hρ (aEps ψ ϱ a)
      (ST.aEps_pos le_rfl ψ ϱ ha ha')).2 hc
    have hl : ∀ᵐ ω ∂P, Lim ψ 1 dir (ofPlane E (h ω))
        (fun n => Rul.fl ψ κ v b n (h ω)) := by
      apply Sqc.ae_lim hD hdir.dir P h hh
      filter_upwards [hw] with ω hω i
      exact Dir.lsc_iff_epi.mp (hω i) (fun n => dep (v n)) (tendsto_dep hv)
    obtain ⟨K, hK, hsmall⟩ := Rul.small_ae hD
    filter_upwards [hl, hsmall P h hh, Nzr.ae_continuous_val P h hD hh,
      ST.ae_isLength hD P h hh, Dir.ae_weyl hD hh] with ω hl hsmall hc hlen hw
    have hr := Lcz.regular_of_curves (ofPlane E (h ω)) hlen (eucCont_of hc)
    refine ⟨?_, hl, hr, ⟨K, hK, hsmall⟩, fun f => ?_⟩
    · intro x y
      simp
    · have he : (fun p => Lcz.W ψ (ofPlane E (h ω)).toExtMetric f p) =
          fun p => ofPlane E (addFun (h ω) f) p :=
        funext fun p => (Lcz.W_apply _ hr f p).trans (hw f p).symm
      rw [he]
      exact (ofPlane E (addFun (h ω) f)).2.2
  obtain ⟨F, hF, hFe⟩ := Rul.exists_factor (b := b) (dir := dir)
    (D := ofPlane E) (E := ofPlane E) hψ.le one_pos hs U
  refine ⟨F, hF, fun {Ω _} P _ h hh => ?_⟩
  obtain ⟨h₀, f, hh₀, hsum⟩ := Rul.decomp hh
  filter_upwards [hgood P h₀ hh₀, Dir.ae_weyl hD hh₀] with ω hg hw
  have he : Rul.Rl ψ κ v b (h ω) = E (h ω) := by
    apply Subtype.ext
    funext p
    rw [Rul.val one_pos hs hg (hsum ω),
      Lcz.W_apply _ hg.reg, ← hw]
    change (E (toPlane (addFun (h₀ ω) (f ω)))).1
      (planeIso.symm (planeIso p.1), planeIso.symm (planeIso p.2)) = _
    rw [← hsum ω, Rul.toPlane_back, planeIso.symm_apply_apply, planeIso.symm_apply_apply]
  rw [← he]
  exact hFe _ _ _ hg (hsum ω)

/-- The chosen critical normalization has one locality functional for every
whole-plane GFF plus continuous addition, independently of its law. -/
theorem reference_universal_locality
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) (U : IGBlueprint.Window) :
    ∃ F : IGBlueprint.Fld U → U × U → ℝ≥0∞, Measurable F ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
        ∀ᵐ ω ∂P, (D (h ω)).internal U = F (LQGMetric.restrictTo U (h ω)) := by
  obtain ⟨ϱ⟩ := ST.nonempty_mollifier (d := 2) (by omega)
  have hb : 0 < 1 / (100 * √(2 : ℕ)) := by positivity
  obtain ⟨a, ha, ha'⟩ := exists_between hb
  obtain ⟨E, hE, hn⟩ := (Proofs.lfpp_tendsto_ae le_rfl ξ.2 ϱ ha ha').2.1
  cases hE with
  | higher hd => omega
  | @plane hψ E hE =>
    have hq : lfppCharge (ξ : ℝ) ϱ a = 2 :=
      (SupercriticalLQGUniqueness.existsUnique_isLFPPExponent ξ).unique
        (Proofs.lfppCharge_plane ξ.2 ϱ ha ha').1 hD.1
    obtain ⟨c, hc, hscale⟩ :=
      SupercriticalLQGUniqueness.Implementation.weakLQGMetric_unique_impl ξ 2 hD.1 D E
        (critical_isWeak ξ D hD)
        (SupercriticalLQGUniqueness.B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric
          (hq ▸ hE))
    obtain ⟨F, hF, he⟩ := normalized_universal_factor ξ.2 ϱ ha ha' E hE hn U
    refine ⟨fun g p => ENNReal.ofReal c * F g p, ?_, fun {Ω _} P _ h hh => ?_⟩
    · exact measurable_pi_iff.mpr fun p => measurable_const.mul
        ((measurable_pi_apply p).comp hF)
    · filter_upwards [he P h hh, hscale P h hh] with ω heω hsω
      funext p
      rw [SupercriticalLQGUniqueness.Uniqueness.Positivity.Witnesses.internal_eq_mul_of_dist_scale
        (E (h ω)) (D (h ω)) _ (ENNReal.ofReal_pos.mpr hc).ne'
        ENNReal.ofReal_ne_top hsω U p, heω]

end CriticalFK.P02
