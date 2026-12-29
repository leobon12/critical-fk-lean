import CriticalFK.P756Whole
import CriticalFK.P471Plan

/-! P756: the once-marked jump factorization at every positive split. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S07 S44 P471

theorem Gap7_of : CriticalFK.P471.Gap7 := by
  intro hlen hcrit hread htransport hdense hpath hmarked happroach hclock z hz
  -- the total length and the label
  obtain ⟨s, u, hs, hu, hzu⟩ : ∃ s u : ℝ, 0 < s ∧ u ∈ Ioo (0 : ℝ) 1 ∧ z = (s * u, s * (1 - u)) := by
    have h0 : 0 < z.1 + z.2 := add_pos hz.1 hz.2
    refine ⟨z.1 + z.2, z.1 / (z.1 + z.2), h0, ⟨div_pos hz.1 h0, ?_⟩, ?_⟩
    · rw [div_lt_one h0]; linarith [hz.2]
    · ext <;> field_simp
      ring
  subst hzu
  -- typical labels on one side
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence
    (R := fun z => ((cutLaw z).map (fun p => branchPath (cutReadout 2 p)) = cornerLaw z ∧
      ∀ᵐ p ∂cutLaw z, CornerRegular (branchPath (cutReadout 2 p)) ∧
        MatchedJumps (cutReadout 2 p)) ∧ FullMarkedLaw (cutLaw z) (cutReadout 2))
    (fun s hs => by
      filter_upwards [hpath s hs, hmarked s hs] with u h1 h2
      exact ⟨⟨h1.1, h1.2.mono fun p hp => ⟨hp.1, hp.2.2.1⟩⟩, h2⟩) hs hu
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 :=
    fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hq : Tendsto (fun n => s * (v n - u)) atTop (𝓝 0) := by
    simpa using (hv'.2.2.2.2.sub_const u).const_mul s
  have hzn : ∀ n, (s * v n, s * (1 - v n)) ∈ F04.positiveQuadrant := fun n =>
    ⟨mul_pos hs (hvs n).1, mul_pos hs (sub_pos.2 (hvs n).2)⟩
  -- one sample space for all labels
  let μ : Measure (S05.D × IGBlueprint.Fld IGBlueprint.dWin) := (S05.K 2 s).prod (levelLaw 0)
  have hK := K_probability hs
  have hL : IsProbabilityMeasure (levelLaw 0) :=
    P202.isProbability_gff IGBlueprint.Lib.N31_1Fin.dwin_adm 0
  have hsm := fun u => (measurable_labelSample htransport 0 u).aemeasurable (μ := μ)
  have hmap : ∀ u ∈ Ioo (0 : ℝ) 1, μ.map (labelSample 0 u) = cutLaw (s * u, s * (1 - u)) :=
    fun u hu => fixed_sample_map htransport hs hu 0
  have hro : ∀ u ∈ Ioo (0 : ℝ) 1, AEMeasurable (cutReadout 2) (μ.map (labelSample 0 u)) :=
    fun u hu => by
      rw [hmap u hu]
      exact (hread _ ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩).1
  have hX : ∀ u ∈ Ioo (0 : ℝ) 1, AEMeasurable (fun w => cutReadout 2 (labelSample 0 u w)) μ :=
    fun u hu => (hro u hu).comp_aemeasurable (hsm u)
  have hlaw : ∀ u ∈ Ioo (0 : ℝ) 1,
      μ.map (fun w => branchPath (cutReadout 2 (labelSample 0 u w))) =
        cornerLaw (s * u, s * (1 - u)) := fun u hu => by
    rw [← hlen _ ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩, ← hmap u hu,
      AEMeasurable.map_map_of_aemeasurable (aem_path (hro u hu)) (hsm u)]
    rfl
  have hnear := near_eventually hcrit hdense hpath happroach htransport hclock hs hu hv
    (fun n => ⟨(hgood n).1, (hgood n).2.1.2⟩) 0
  have hmass : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n => μ {w | branchPath (cutReadout 2 (labelSample 0 (v n) w)) ∈ Big T ε})
        atTop (𝓝 (μ {w | branchPath (cutReadout 2 (labelSample 0 u w)) ∈ Big T ε})) := by
    intro T ε hε
    have e : ∀ u ∈ Ioo (0 : ℝ) 1,
        μ {w | branchPath (cutReadout 2 (labelSample 0 u w)) ∈ Big T ε} =
          cornerLaw (s * u, s * (1 - u)) (Big T ε) := fun u hu => by
      rw [← hlaw u hu, Measure.map_apply_of_aemeasurable (aem_path (hX u hu)) (measurable_Big T ε)]
      rfl
    simp_rw [e u hu, fun n => e (v n) (hvs n)]
    have ez : ∀ n, (s * v n, s * (1 - v n)) =
        (s * u + s * (v n - u), s * (1 - u) - s * (v n - u)) := fun n => by
      ext <;> dsimp only <;> ring
    simp_rw [ez]
    exact big_tendsto hz hq (fun n => by
      have := hzn n
      rwa [ez n] at this) T hε
  rw [← hmap u hu]
  refine full_map_back (hsm u) (hro u hu) (full_of_horizons (hX u hu) ?_ ?_)
  · rw [hlaw u hu]
    exact (P149.L5_1_of.2 _ hz).2.1
  · intro n f hf hfi hf1 T ε hε P hP A hA
    refine horizon (hX u hu) (fun k => hX (v k) (hvs k)) (fun k => ?_) hnear (hmass T ε hε)
      hf hfi hf1 hP hA
    refine P471.full_map (hsm (v k)) (hro _ (hvs k)) ?_
    rw [hmap _ (hvs k)]
    exact (hgood k).2.2

#print axioms Gap7_of
end CriticalFK.P756
