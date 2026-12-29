import CriticalFK.P39Maps
import IGBlueprint.Lib.N23_1PastChartRead
import IGBlueprint.Lib.N46_3FinRdXJor

/-! Joint boundary readout for normalized Jordan charts. The readout is
Borel on the ambient parameter space, including invalid windows; its
geometric specification is asserted only on actual Jordan windows. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding Wall
open scoped ComplexOrder
namespace CriticalFK.P204

theorem normalizedChart_conformal {U : Window} {s : ℝ} {f : SphereMap}
    (h : Lib.N45_1Fin.Chart U s f) :
    SupercriticalConformalCovariance.IsConformalBijection
      (localCoord f) (ball 0 1) (points U) := by
  refine ⟨Lib.N34_5Fin.chart_diff h.norm,
    fun z hz => (Lib.N34_5Fin.chart_val h.norm hz).1,
    Lib.N34_5Fin.chart_inj h.norm, ?_⟩
  intro z hz
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := h.norm.1.2.2.1.surjOn (mem_image_of_mem pt hz)
  exact ⟨w, hw, congrArg value he⟩

theorem normalizedChart_component {U : Window} {s : ℝ} {f : SphereMap}
    (h : Lib.N45_1Fin.Chart U s f) :
    points (MoT.S05M2.cpt U 0) = points U := by
  have hf := normalizedChart_conformal h
  have hc : IsConnected (points U) := by
    rw [← hf.2.image_eq]
    exact (isConnected_ball (x := (0 : ℂ)) one_pos).image _ hf.1.continuousOn
  exact hc.isPreconnected.connectedComponentIn h.zero_mem

theorem normalizedChart_disky {U : Window} {s : ℝ} {f : SphereMap}
    (h : Lib.N45_1Fin.Chart U s f) (hb : Bornology.IsBounded (points U)) :
    MoT.S05M2.Disky U 0 := by
  refine ⟨h.zero_mem, ?_, ?_⟩
  · rw [normalizedChart_component h]
    exact InteractingSLE.isSimplyConnected_of_isConformalBijection isOpen_ball
      (normalizedChart_conformal h) (InteractingSLE.isSimplyConnected_ball 0 one_pos)
  · rw [normalizedChart_component h]
    intro he
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).1 hb
    have ht := hr (show (r : ℂ) ∈ points U by rw [he]; trivial)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at ht
    exact (not_lt_of_ge (le_abs_self r)) ht

theorem normalizedChart_rmap {U : Window} {s : ℝ} {f : SphereMap}
    (h : Lib.N45_1Fin.Chart U s f) (hb : Bornology.IsBounded (points U)) :
    ∀ z ∈ ball (0 : ℂ) 1, pt (MoT.S05M2.rmap U 0 z) = f (pt z) := by
  have hn : MoT.S05M2.IsNorm U 0 (localCoord f) := by
    refine ⟨?_, h.at_zero, ?_⟩
    · rw [normalizedChart_component h]
      exact normalizedChart_conformal h
    · rw [h.norm.2.2]
      exact_mod_cast Real.exp_pos (-s)
  intro z hz
  rw [← MoT.S05M2.rmap_unique (normalizedChart_disky h hb) hn hz]
  exact (Lib.N34_5Fin.chart_val h.norm hz).2.symm

/-- A single readout, with equality on the entire closed disk for every
bounded normalized chart. No measurability of an epsilon chart is assumed. -/
theorem exists_normalizedBoundaryReadout :
    ∃ F : Window × ℂ → Sph, Measurable F ∧
      ∀ (U : Window) (s : ℝ) (f : SphereMap),
        Lib.N45_1Fin.Chart U s f → Bornology.IsBounded (points U) →
          ∀ z ∈ closure (ball (0 : ℂ) 1), F (U, z) = f (pt z) := by
  have hm : Measurable fun x : Window × ℂ => pt (MoT.S05M2.rmap x.1 0 x.2) :=
    OnePoint.continuous_coe.measurable.comp (MoT.S05M2.measurable_rmap.comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  obtain ⟨F, hF, he⟩ := Lib.N23_1.exists_closed_disk_read hm
  exact ⟨F, hF, fun U s f hf hb => he U f hf.cont (normalizedChart_rmap hf hb)⟩

/-- On each bounded Jordan window containing zero, the same Borel readout
is an injective continuous boundary parametrization. -/
theorem exists_jordanBoundaryReadout :
    ∃ F : Window × ℂ → Sph, Measurable F ∧
      ∀ (U : Window), JordanDisk (onSphere U) →
        Bornology.IsBounded (points U) → (0 : ℂ) ∈ points U →
          ∃ s f, Lib.N45_1Fin.Chart U s f ∧ InjOn f (closure disc) ∧
            ∀ z ∈ closure (ball (0 : ℂ) 1), F (U, z) = f (pt z) := by
  obtain ⟨F, hF, he⟩ := exists_normalizedBoundaryReadout
  refine ⟨F, hF, fun U hU hb h0 => ?_⟩
  obtain ⟨g, hg, hi⟩ := hU
  obtain ⟨s, f, hf, hfi⟩ := Lib.N46_3Fin.RdX.exists_norm_inj hg hi h0
  exact ⟨s, f, hf, hfi, he U s f hf hb⟩

end CriticalFK.P204
