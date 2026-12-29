import CriticalFK.P986Plan
import IGBlueprint.Lib.N25_3FinVers
import IGBlueprint.Lib.N37_4FinLawInhA

/-! P1060: a fixed chart has an ambient representative almost surely (`P986.Gap2`).
The zero-boundary field of the chart image, extended by zero to the disk, is pulled
back to the half-plane; its law there is the zero-boundary law, by characters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1060
open CriticalFK.P25 CriticalFK.P986

/-- The image of the half-plane in the disk, as a window. -/
theorem exists_window {f : SphereMap} (hf : Gd f) :
    ∃ W : Window, points W = P460.dsk '' V f :=
  ⟨⟨P460.dsk '' V f, Disc.isOpen_image hf.V_open (P460.hdsk.1.mono hf.V_sub)
    (P460.hdsk.2.injOn.mono hf.V_sub)⟩, rfl⟩

/-- The ambient pullback reads a test which has the Green variance of the half-plane. -/
theorem pull_test {f : SphereMap} (hf : Gd f) {W : Window}
    (hW : points W = P460.dsk '' V f) (φ : HTest) :
    ∃ ψ : Test dWin, (∀ E : Fld dWin, ambientPull f E φ = E ψ) ∧
      greenCov (points W) ψ ψ = greenCov (points hWin) φ φ := by
  have hc := diskCoord_conf hf hW
  have hWd := chartWindow_le hf hW
  obtain ⟨P, hPs, hPe, -, hPj⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := dWin) (V := hWin)
    hc.1 hc.2.injOn (fun z hz => hWd (hc.2.mapsTo hz)) (b := fun _ => (0 : ℝ)) continuousOn_const
  refine ⟨P φ, fun E => by rw [ambientPull, hPe]; simp, ?_⟩
  have he : (P φ : ℂ → ℝ) = confPushTest hc φ := by
    ext w
    by_cases hw : w ∈ points W
    · obtain ⟨z, hz, rfl⟩ := hc.2.surjOn hw
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2
        (QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hc.1 hc.2.injOn hz)))
        ((hPj φ z hz).trans (Lib.N24_1Fin.confPush_gen hc φ hz).symm)
    · have hP0 : P φ w = 0 := image_eq_zero_of_notMem_tsupport (fun h => hw (by
        obtain ⟨z, hz, he⟩ := hPs φ h
        exact he ▸ hc.2.mapsTo hz))
      have hQ0 : confPushTest hc φ w = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hw ((confPushTest hc φ).tsupport_subset h))
      rw [hP0, hQ0]
  rw [he]
  exact Lib.N4_1.greenCov_subdomain_transport hc subset_rfl hWin.isOpen W.isOpen
    hc.2.image_eq φ φ

theorem measurable_pull {f : SphereMap} (hf : Gd f) : Measurable (ambientPull f) := by
  have h := measurable_ambientPull (Ω := Unit) (fun _ => f) (fun _ => hf)
    (fun _ _ => measurable_const)
  have hi : Measurable fun E : Fld dWin => ((), E) := measurable_const.prodMk measurable_id
  exact h.comp hi

/-- The zero-boundary law of the half-plane is the pullback of a law on ambient fields. -/
theorem exists_law {f : SphereMap} (hf : Gd f) :
    ∃ ν : Measure (Fld dWin), IsProbabilityMeasure ν ∧ ν.map (ambientPull f) = P460.zeroLaw := by
  obtain ⟨W, hW⟩ := exists_window hf
  have hb : Bornology.IsBounded (W : Set ℂ) :=
    P201.bd_dWin.2.subset (chartWindow_le hf hW)
  obtain ⟨ν, hν, hc⟩ := Lib.N25_3Fin.exists_zero_field
    (LQGMetric.zbAdmissible_of_isBounded hb) dWin
  have hm := measurable_pull hf
  have hadm := IGBlueprint.Lib.N7_1F.hWin_adm
  have p1 : IsProbabilityMeasure (ν.map (ambientPull f)) := inferInstance
  have p2 : IsProbabilityMeasure P460.zeroLaw := P202.isProbability_gff hadm 0
  refine ⟨ν, hν, Lib.N37_4Fin.law_ext fun φ => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := pull_test hf hW φ
  rw [integral_map hm.aemeasurable (Lib.N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable,
    P202.gff_char_const hadm 0 φ]
  simp only [h1]
  rw [hc ψ, h2]
  unfold Lib.N25_1Fin.egau charGaussian
  push_cast
  congr 1
  simp only [zero_mul, mul_zero, zero_sub]

theorem Gap2_of : CriticalFK.P986.Gap2 := by
  intro f hf c
  obtain ⟨ν, hν, he⟩ := exists_law hf
  obtain ⟨W, hW⟩ := exists_window hf
  have hc := diskCoord_conf hf hW
  have hWd := chartWindow_le hf hW
  have hm := measurable_pull hf
  have i1 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn dWin
  have hs : NullMeasurableSet {u : HField | ∃ E : Fld dWin, ambientPull f E = shift u c}
      P460.zeroLaw := by
    have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    have p2 : IsProbabilityMeasure P460.zeroLaw :=
      P202.isProbability_gff IGBlueprint.Lib.N7_1F.hWin_adm 0
    exact Pf.S18_N7m.nullMeasurableSet_proj P460.zeroLaw
      (E := {q : HField × Fld dWin | ambientPull f q.2 = shift q.1 c})
      (measurableSet_eq_fun (hm.comp measurable_snd)
        ((Lib.N14_1.measurable_shift_c c).comp measurable_fst))
  rw [← he] at hs ⊢
  have hall : ambientPull f ⁻¹' {u : HField | ∃ E : Fld dWin, ambientPull f E = shift u c}ᶜ = ∅ := by
    refine eq_empty_of_forall_notMem fun E hE => hE ⟨shift E c, ?_⟩
    exact Lib.N21_2.pullAdd_shift_window hc.1 hc.2.injOn
      (fun z hz => hWd (hc.2.mapsTo hz)) continuousOn_const E c
  rw [ae_iff]
  exact (Measure.map_apply₀ hm.aemeasurable hs.compl).trans (by rw [hall, measure_empty])

#print axioms Gap2_of
end CriticalFK.P1060
