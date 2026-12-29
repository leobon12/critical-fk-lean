import CriticalFK.P474Inputs
import CriticalFK.P149CornerLaw
import CriticalFK.S44StatementsMap

/-! The one-branch law rules out the empty fallback in the definition of `crit`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem no_tours_cut_negative (γ : ℝ) (d : S05.MarkedD) (n : ℕ)
    {g : S05.Geometry} (hg : ∀ j, g.excursion j = none)
    {ch : S05.PinchDisk S05.D} (hc : S05.rawCut γ d g n = some ch) :
    ch.positive = false := by
  unfold S05.rawCut at hc
  dsimp only at hc
  split at hc
  · cases Option.some.inj hc
    simp [S05.isPositiveBirth, hg]
  · cases hc

theorem no_tours_count (γ : ℝ) (d : S05.MarkedD) (s t : ℝ≥0) (ε : ℝ)
    {g : S05.Geometry} (hg : ∀ j, g.excursion j = none) :
    S05.positiveCount (S05.rawCut γ d g) s t ε = 0 := by
  have he : {n | ∃ ch, S05.rawCut γ d g n = some ch ∧
      ch.positive = true ∧ S05.InWindow s t ε (2 * ε) ch} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro n ⟨ch, hc, hp, _⟩
    have hn := no_tours_cut_negative γ d n hg hc
    rw [hn] at hp
    cases hp
  simp [S05.positiveCount, he]

theorem no_tours_clock (γ : ℝ) (d : S05.MarkedD) (s : ℝ≥0)
    {g : S05.Geometry} (hg : ∀ j, g.excursion j = none) :
    S05.quantumClock γ d g s = 0 := by
  simp only [S05.quantumClock, S05.recoveredClock, no_tours_count γ d _ _ _ hg, zero_div]
  exact tendsto_const_nhds.limUnder_eq

theorem no_tours_duration (γ : ℝ) (d : S05.MarkedD)
    {g : S05.Geometry} (hg : ∀ j, g.excursion j = none) :
    S05.duration γ d g = 0 := by
  simp [S05.duration, no_tours_clock γ d _ hg]

theorem positive_lifetime (h : S44.P5_3) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂S44.cutLaw z, 0 < (branchPath (cutReadout 2 p)).1 := by
  have hr := ((P149.L5_1_of.2 z hz).2.1).mono fun _ hv => hv.1
  rw [← (cuttingLaw h hz).2.1.2.1] at hr
  exact ae_of_ae_map
    (measurable_branchPath.comp_aemeasurable (cuttingLaw h hz).1.1) hr

theorem critMap_exists_of (h : CriticalFK.S44.P5_3) : CriticalFK.S44.CritMap_exists := by
  by_contra hn
  change ¬ ∃ G, S44.IsCritMap G at hn
  have e : S44.crit = fun _ => S05.emptyGeometry := by
    rw [S44.crit, dite_eq_right hn]
  have hz : ((1, 1) : ℝ × ℝ) ∈ F04.positiveQuadrant := ⟨one_pos, one_pos⟩
  have := cut_prob hz
  have := S44.critLaw_prob
  have hS : MeasurableSet {g : S05.Geometry | ∀ j, g.excursion j = none} := by
    have he : {g : S05.Geometry | ∀ j, g.excursion j = none} =
        ⋂ j, {g | P106.has j g}ᶜ := by
      ext g
      simp [P106.has, Option.eq_none_iff_forall_not_mem]
    rw [he]
    exact MeasurableSet.iInter fun j => (P106.has_meas j).compl
  have hg : ∀ᵐ g ∂S44.critLaw, ∀ j, g.excursion j = none := by
    rw [S44.critLaw, ae_map_iff S44.measurable_crit.aemeasurable hS]
    exact ae_of_all _ fun _ _ => by rw [e]; rfl
  have hd : ∀ᵐ p ∂S44.cutLaw (1, 1), ∀ j, p.2.excursion j = none :=
    Measure.quasiMeasurePreserving_snd.ae hg
  obtain ⟨p, hp, hpos⟩ := (hd.and (positive_lifetime h hz)).exists
  change 0 < S05.duration 2 p.1 p.2 at hpos
  rw [no_tours_duration 2 p.1 hp] at hpos
  exact (lt_irrefl 0) hpos

theorem fine_of_cutting (h : S44.P5_3) : ∀ᵐ g ∂S44.critLaw, P100.Fine2 g :=
  S44.critLaw_fine (critMap_exists_of h)

end CriticalFK.P474
