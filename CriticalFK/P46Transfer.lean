import CriticalFK.P03ChartMeasurable
import CriticalFK.P40Reference
import CriticalFK.S02StatementsSphere
import CriticalFK.S01StatementsLocalLaws

/-! Joint comparison events and the separated-sample transfer in L2.8. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P46

theorem measurable_chg_family {T : Type} [MeasurableSpace T]
    {U V : Window} (γ : ℝ) (f : T → ℂ → ℂ)
    (hf : ∀ t, MoT.Conf (f t) V U)
    (hm : ∀ z ∈ points V, Measurable fun t => f t z) :
    Measurable fun p : T × Fld U => MoT.chg γ V (f p.1) p.2 := by
  exact (Lib.N29_2.measurable_pullAdd_chartFamily f (fun t => MoT.corr γ (f t))
    (fun t => (hf t).diff) (fun t => (hf t).inj) (fun t => (hf t).maps) hm
    (fun t => (hf t).corr_cont γ) (fun z hz =>
      measurable_const.mul (Real.measurable_log.comp
        (P03.measurable_chart_deriv (fun t => (hf t).diff) hm hz).norm))).comp
          measurable_swap

/-- Both metric rules are read on fixed windows; the coordinate map varies jointly
with the field. This also applies when the small chart is only contained in the large one. -/
theorem measurableSet_chart_domination {T : Type} [MeasurableSpace T]
    {U V W : Window} (γ : ℝ) (f g ψ : T → ℂ → ℂ)
    (hf : ∀ t, MoT.Conf (f t) U W) (hg : ∀ t, MoT.Conf (g t) V W)
    (hψ : ∀ t, ContinuousOn (ψ t) (points V))
    (hψU : ∀ t, MapsTo (ψ t) (points V) (points U))
    (hfm : ∀ z ∈ points U, Measurable fun t => f t z)
    (hgm : ∀ z ∈ points V, Measurable fun t => g t z)
    (hψm : ∀ z ∈ points V, Measurable fun t => ψ t z)
    (M : Fld U → P02.Distance U) (N : Fld V → P02.Distance V)
    (hM : Measurable M) (hN : Measurable N) :
    MeasurableSet {p : T × Fld W | ∀ x y : V,
      M (MoT.chg γ U (f p.1) p.2)
          (⟨ψ p.1 x, hψU p.1 x.2⟩, ⟨ψ p.1 y, hψU p.1 y.2⟩) ≤
        N (MoT.chg γ V (g p.1) p.2) (x, y)} := by
  let F (t : T) : C(V, U) := ⟨fun x => ⟨ψ t x, hψU t x.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp (hψ t)).subtype_mk _⟩
  let a : T × Fld W → P02.Distance V := fun p =>
    (M (MoT.chg γ U (f p.1) p.2)).comp ((F p.1).prodMap (F p.1))
  let b : T × Fld W → P02.Distance V := fun p =>
    N (MoT.chg γ V (g p.1) p.2)
  have ha : Measurable a := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro xy
    have hx : Measurable fun p : T × Fld W => F p.1 xy.1 :=
      ((hψm xy.1 xy.1.2).comp measurable_fst).subtype_mk
    have hy : Measurable fun p : T × Fld W => F p.1 xy.2 :=
      ((hψm xy.2 xy.2.2).comp measurable_fst).subtype_mk
    exact continuous_eval.measurable.comp
      ((hM.comp (measurable_chg_family γ f hf hfm)).prodMk (hx.prodMk hy))
  have hb : Measurable b := hN.comp (measurable_chg_family γ g hg hgm)
  have hc : IsClosed {p : P02.Distance V × P02.Distance V | ∀ xy, p.1 xy ≤ p.2 xy} := by
    simp only [setOf_forall]
    apply isClosed_iInter
    intro xy
    exact isClosed_le (continuous_eval.comp (continuous_fst.prodMk continuous_const))
      (continuous_eval.comp (continuous_snd.prodMk continuous_const))
  have he : {p : T × Fld W | ∀ x y : V,
      M (MoT.chg γ U (f p.1) p.2)
          (⟨ψ p.1 x, hψU p.1 x.2⟩, ⟨ψ p.1 y, hψU p.1 y.2⟩) ≤
        N (MoT.chg γ V (g p.1) p.2) (x, y)} =
      (fun p => (a p, b p)) ⁻¹' {p | ∀ xy, p.1 xy ≤ p.2 xy} := by
    ext p
    exact ⟨fun h xy => h xy.1 xy.2, fun h x y => h (x, y)⟩
  rw [he]
  exact hc.measurableSet.preimage (ha.prodMk hb)

/-- Use the joint observation law, retaining the independent translation and
restricting the event to separated sampling boxes exactly as in L2.8. -/
theorem separated_sample_transfer (h28 : S01.L2_8)
    (q : ℝ → ℝ) (hq : S01.SmoothTranslationDensity q)
    (k m : ℕ) (hk : 1 ≤ k)
    (U : Fin k → Set ℂ) (D : Fin k → Window) (V : Fin m → Window)
    (ρ : ∀ j, Test (V j)) (hsep : S01.SeparatedPatches U D V)
    (hρ : ∀ j, (∫ z : ℂ, ρ j z) = 1)
    (E : Set ((∀ j, Fld (V j)) × (Fin k → ℂ))) (hE : MeasurableSet E)
    (hfixed : ∀ p : Fin k → ℂ,
      ∀ᵐ h ∂S01.wholePlaneLaw, (S01.jointPin V ρ h, p) ∈ E) :
    ∀ᵐ hp ∂(S01.observationSampleLaw k m q V ρ).restrict {x | ∀ i, x.2 i ∈ U i},
      hp ∈ E := by
  have hm : Measurable (S01.jointPin (U := ⊤) V ρ) :=
    Measurable.of_eval fun j => P40.measurable_pin_restrict le_top (ρ j)
  letI : IsProbabilityMeasure S01.wholePlaneLaw := P40.ReferenceObjects_of.1
  letI : IsProbabilityMeasure (S01.observationReference V ρ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  letI : SigmaFinite S01.cylinderLebesgue := by
    unfold S01.cylinderLebesgue
    infer_instance
  have hf : ∀ p : Fin k → ℂ, ∀ᵐ h ∂S01.observationReference V ρ, (h, p) ∈ E := by
    intro p
    exact (ae_map_iff hm.aemeasurable ((measurable_id.prodMk measurable_const) hE)).mpr
      (hfixed p)
  apply (h28.1 q hq k hk m U D V ρ hsep hρ).2.2.ae_le
  apply (Measure.ae_prod_iff_ae_ae hE).mpr
  apply (Measure.ae_ae_comm (p := fun h p => (h, p) ∈ E) hE).mpr
  exact Eventually.of_forall hf

end CriticalFK.P46
