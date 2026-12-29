import CriticalFK.P204WallPath
import CriticalFK.P204ArcComponents
import CriticalFK.P204EnumerationClean
import CriticalFK.P204Literature

/-! HF9: one Borel enumeration of proper directed arcs over all valid
walls. No Palm law or Minkowski-content statement is used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P204
open S10

attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable
  Lib.PathMeasurable.sph_borel

def excursionArc (g : C(ℝ, Sph)) (v : Option (ℝ × ℝ)) : Option Curve :=
  if v.isSome then some (pathArc g (v.getD (0, 0))) else none

theorem excursionArc_eq_some (g : C(ℝ, Sph)) (v : Option (ℝ × ℝ)) (a : Curve) :
    excursionArc g v = some a ↔ ∃ t, v = some t ∧ pathArc g t = a := by
  cases v <;> simp [excursionArc]

theorem measurable_excursionArc :
    Measurable (fun x : C(ℝ, Sph) × Option (ℝ × ℝ) => excursionArc x.1 x.2) :=
  Measurable.ite (measurableSet_isSome.preimage measurable_snd)
    (measurable_option_some.comp (measurable_pathArc.comp
      (measurable_fst.prodMk ((measurable_option_getD (0, 0)).comp measurable_snd))))
    measurable_const

/-- Includes whole loops inside the window, tangencies, empty intersections
and arbitrarily small components: only proper components receive slots. -/
theorem exists_arcEnumerator (B : Window) : ∃ F, ArcEnumerator B F := by
  obtain ⟨G, hG, hGspec⟩ := exists_wallPath
  choose E hE hEspec using fun q : ℚ =>
    exists_excursionInterval_readout (Lib.N4_1.isOpen_onSphere B) (q : ℝ)
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let C : Wall → ℕ → Option Curve := fun W n => excursionArc (G W) (E (e n) (G W))
  have hC : Measurable C := Measurable.of_eval fun n =>
    measurable_excursionArc.comp (hG.prodMk ((hE (e n)).comp hG))
  have hCs : ∀ W, W.Valid → ∀ a, ProperArc B W a ↔ ∃ n, C W n = some a := by
    intro W hW a
    obtain ⟨f, hf, hi, hfg⟩ := hGspec W hW
    constructor
    · intro ha
      obtain ⟨q, v, hv, hav⟩ := properArc_chart_interval hW hf hi hfg ha
      obtain ⟨n, hn⟩ := he q
      refine ⟨n, (excursionArc_eq_some _ _ _).2 ⟨v, ?_, ?_⟩⟩
      · rw [hn]
        exact (hEspec q (G W) v).2 hv
      · rw [pathArc_eq_chartArc hfg]
        exact hav.symm
    · rintro ⟨n, hn⟩
      obtain ⟨v, hv, hva⟩ := (excursionArc_eq_some _ _ _).1 hn
      have hp := excursion_chartArc_proper hW hf hi hfg ((hEspec (e n) (G W) v).1 hv)
      rw [← pathArc_eq_chartArc hfg, hva] at hp
      exact hp
  refine ⟨fun W => cleanArcSlots (C W), measurable_cleanArcSlots.comp hC, ?_⟩
  intro W hW
  exact ⟨fun a => (hCs W hW a).trans (cleanArcSlots_occurs (C W) a).symm,
    cleanArcSlots_unique (C W)⟩

theorem componentEnumeration : ComponentEnumeration :=
  fun B _ => exists_arcEnumerator B

theorem arcEnumerator (B : Window) : ArcEnumerator B (arcEnumeration B) :=
  Classical.epsilon_spec (exists_arcEnumerator B)

end CriticalFK.P204
