import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N22_1CollarTransport

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open LQGMetric.MarkovHarm QuantumZipper.CameronMartin InteractingSLE.GFF
open IGBlueprint.Lib IGBlueprint.Lib.N30_2EnergyDistribution
open IGBlueprint.Lib.N30_2MultiplierRiesz

namespace CriticalFK.P224

/-- Cameron--Martin for an actual distribution represented by completed
Dirichlet energy. No boundary regularity or pointwise trace is required. -/
theorem equivalent_shift_energy {U : Window} (hU : ZBAdmissible U)
    (hne : (points U).Nonempty) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U}
    (hh : IsZeroBoundaryGFF U h P) (v : gradClosure U (zeroSpace U)) :
    Equivalent ((P.map h).map (· + energyDist hne hU v)) (P.map h) := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_gradLin U v)
  choose f hf using hs
  have hfv : Tendsto (fun n => gradFeat (U : Set ℂ) (f n).1) atTop (𝓝 v.1) := by
    have he : (fun n => gradLin U (f n)) = s := funext hf
    exact continuous_subtype_val.continuousAt.tendsto.comp (he ▸ hlim)
  let X : Test U → Ω → ℝ := fun φ ω => h ω φ
  have hX : IsZBGFFProcess U X P := hh.process
  let σ : ℕ → Test U →₀ ℝ := fun n => MQ.cmSigma (f n)
  have hc : Tendsto (fun p : ℕ × ℕ =>
      cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); P]) atTop
      (𝓝 ⟪v.1, v.1⟫) := by
    have he (p : ℕ × ℕ) :
        cov[CameronMartin.comb X (σ p.1), CameronMartin.comb X (σ p.2); P] =
        ⟪gradFeat U (f p.1).1, gradFeat U (f p.2).1⟫ := by
      dsimp only [σ]
      rw [N4_1.comb_cmSigmaW, N4_1.comb_cmSigmaW, hX.covariance_eq,
        zeroGFFTestCov_eq_inner hU, MQ.zbRiesz_cmTestOn_mq hU,
        MQ.zbRiesz_cmTestOn_mq hU]
    simp only [he]
    rw [← prod_atTop_atTop_eq]
    exact (hfv.comp tendsto_fst).inner (hfv.comp tendsto_snd)
  have hm : ∀ φ : Test U, Tendsto (fun n => covShift X P (σ n) φ) atTop
      (𝓝 (energyDist hne hU v φ)) := by
    intro φ
    have he (n : ℕ) : covShift X P (σ n) φ = ⟪zbRiesz U φ, gradFeat U (f n).1⟫ := by
      rw [MQ.covShift_cmSigma hU hne hX,
        inner_zbRiesz_gradFeat hU (exists_pos_energy_zeroSpace_m7d U.isOpen hne) φ (f n).2]
    simp only [he]
    exact tendsto_const_nhds.inner hfv
  obtain ⟨h₁, h₂⟩ := GaussCM.map_shift_equiv hX.gaussian hX.measurable hX.centered σ _ _ hc hm
  have hadd := N25_2.measurable_add_fld (energyDist hne hU v)
  have he₁ : ((P.map h).map (· + energyDist hne hU v)).map N25_2.ev =
      P.map (fun ω φ => X φ ω + energyDist hne hU v φ) := by
    rw [Measure.map_map N25_2.measurable_ev hadd,
      Measure.map_map (N25_2.measurable_ev.comp hadd) hh.measurable]
    rfl
  have he₂ : (P.map h).map N25_2.ev = P.map (fun ω φ => X φ ω) := by
    rw [Measure.map_map N25_2.measurable_ev hh.measurable]
    rfl
  exact ⟨N25_2.ac_of_map_ev (by rw [he₁, he₂]; exact h₁),
    N25_2.ac_of_map_ev (by rw [he₁, he₂]; exact h₂)⟩

/-- Supported ambient energy restricts to genuine Dirichlet energy on
the open intersection, including a shared rough boundary. -/
theorem energyDist_restrict {U V : Window} (hVU : V ≤ U)
    (hU : ZBAdmissible U) (hne : (points V).Nonempty)
    (v : gradClosure V (zeroSpace V)) :
    restrictDist V (energyDist (hne.mono hVU) hU (inclEnergy hVU v)) =
      energyDist hne (zbAdmissible_mono hVU hU) v := by
  apply N25_2.fld_ext
  intro φ
  change ⟪testVector (testIncl V U φ), inclEnergy hVU v⟫ = ⟪testVector φ, v⟫
  have hs : tsupport (testIncl V U φ) ⊆ points V := by
    rw [coe_testIncl hVU]
    exact φ.tsupport_subset
  rw [N22_1.inner_inclEnergy_local (hne.mono hVU) hU hne hVU _ hs]
  congr 2
  ext z
  exact congrFun (coe_testIncl hVU φ) z

#print axioms equivalent_shift_energy
#print axioms energyDist_restrict

end CriticalFK.P224
