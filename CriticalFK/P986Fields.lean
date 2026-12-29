import CriticalFK.P986Core
import MoT.Pf.S18_N7ma

/-! Joint chart pullback, its injectivity, and ambient representatives. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open SupercriticalConformalCovariance.BiLip.PortRev
open scoped ENNReal NNReal Classical
namespace CriticalFK.P986
open CriticalFK.P25

def diskCoord (f : SphereMap) (z : ℂ) : ℂ := P460.dsk (localCoord f z)

def ambientPull (f : SphereMap) (E : Fld dWin) : HField :=
  pullAdd hWin (diskCoord f) (fun _ => 0) E

theorem diskCoord_conf {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) : IsConformalBijection (diskCoord f) hWin W := by
  refine ⟨P460.hdsk.1.comp hf.diff (fun z hz => (hf.coe hz).1), ?_, ?_, ?_⟩
  · intro z hz
    change diskCoord f z ∈ points W
    rw [hW]
    exact ⟨localCoord f z, ⟨z, hz, rfl⟩, rfl⟩
  · intro z hz w hw he
    exact hf.injOn hz hw (P460.hdsk.2.injOn (hf.coe hz).1 (hf.coe hw).1 he)
  · intro w hw
    change w ∈ points W at hw
    rw [hW] at hw
    obtain ⟨v, ⟨z, hz, rfl⟩, rfl⟩ := hw
    exact ⟨z, hz, rfl⟩

theorem chartWindow_le {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) : W ≤ dWin := by
  intro w hw
  change w ∈ points W at hw
  rw [hW] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  exact P460.dsk_mem (hf.V_sub hz)

theorem pullAdd_injective {U W : Window} {g : ℂ → ℂ}
    (hg : IsConformalBijection g U W) :
    Function.Injective (pullAdd U g (fun _ => 0) : Fld W → Fld U) := by
  intro K J he
  rw [P38.pullAdd_zero_eq_distPullback hg, P38.pullAdd_zero_eq_distPullback hg] at he
  apply Lib.N25_2.fld_ext
  intro φ
  have ht := congrArg (fun T : Fld U => T (confPushTest (inverse_conformal hg) φ)) he
  simpa only [distPullback_apply, confPushTest_inverse_right] using ht

theorem pull_restrict {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) (E : Fld dWin) :
    pullAdd hWin (diskCoord f) (fun _ => 0) (restrictField W E) = ambientPull f E := by
  have hc := diskCoord_conf hf hW
  rw [← Lib.N21_2.pullAdd_id_restrict (chartWindow_le hf hW)]
  simpa only [ambientPull, Function.id_comp, zero_add] using
    Lib.N4_6FieldCompose.pullAdd_comp (a := fun _ => (0 : ℝ)) (b := fun _ => (0 : ℝ))
    differentiableOn_id (injOn_id _)
    (chartWindow_le hf hW) continuousOn_const hc.1 hc.2.injOn hc.2.mapsTo
    continuousOn_const E

theorem representative_unique {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) {K : Fld W} {E : Fld dWin} {u : HField}
    {c : ℝ} (hK : pullAdd hWin (diskCoord f) (fun _ => 0) K = shift u c)
    (hE : ambientPull f E = shift u c) : K = restrictField W E := by
  apply pullAdd_injective (diskCoord_conf hf hW)
  rw [pull_restrict hf hW, hK, hE]

theorem measurable_ambientPull {Ω : Type} [MeasurableSpace Ω]
    (F : Ω → SphereMap) (hF : ∀ ω, Gd (F ω))
    (hm : ∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) :
    Measurable (fun q : Ω × Fld dWin => ambientPull (F q.1) q.2) := by
  have hcoord (z : ℂ) (hz : z ∈ H) : Measurable fun ω => diskCoord (F ω) z := by
    have hsub : Measurable fun ω => (⟨localCoord (F ω) z, (hF ω).coe hz |>.1⟩ : H) :=
      (hm z hz).subtype_mk
    exact (continuousOn_iff_continuous_domRestrict.1 P460.hdsk.1.continuousOn).measurable.comp hsub
  have hp := Lib.N29_2.measurable_pullAdd_chartFamily (U := dWin) (V := hWin)
    (fun ω => diskCoord (F ω)) (fun _ => (0 : ℂ → ℝ))
    (fun ω => P460.hdsk.1.comp (hF ω).diff (fun z hz => ((hF ω).coe hz).1))
    (fun ω z hz w hw he => (hF ω).injOn hz hw
      (P460.hdsk.2.injOn ((hF ω).coe hz).1 ((hF ω).coe hw).1 he))
    (fun ω z hz => P460.dsk_mem ((hF ω).coe hz).1)
    hcoord (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  exact hp.comp measurable_swap

/-- Existential quantification over ambient fields costs only completion. -/
theorem nullMeasurable_hasRepresentative {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (F : Ω → SphereMap) (hF : ∀ ω, Gd (F ω))
    (hm : ∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) (c : ℝ) :
    NullMeasurableSet {q : Ω × HField | ∃ E : Fld dWin,
      ambientPull (F q.1) E = shift q.2 c} (P.prod P460.zeroLaw) := by
  apply Pf.S18_N7m.nullMeasurableSet_proj (P.prod P460.zeroLaw)
    (E := {q : (Ω × HField) × Fld dWin | ambientPull (F q.1.1) q.2 = shift q.1.2 c})
  apply measurableSet_eq_fun
  · exact (measurable_ambientPull F hF hm).comp (measurable_fst.fst.prodMk measurable_snd)
  · exact (Lib.N14_1.measurable_shift_c c).comp measurable_fst.snd

#print axioms measurable_ambientPull
#print axioms nullMeasurable_hasRepresentative
#print axioms representative_unique
end CriticalFK.P986
