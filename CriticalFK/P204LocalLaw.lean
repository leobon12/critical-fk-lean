import CriticalFK.P204OffWall
import CriticalFK.P204LocalRegularity

/-! Removal at the level of laws on an arbitrary window. This applies
directly on a slit window; no extension of a slit field across its
prescribed boundary is required. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint
open InteractingSLE.GFF (testIncl coe_testIncl)

namespace CriticalFK.P204
open S10

/-- Equality of the characteristic functions off a thin closed set
determines any two regular finite field laws on the same window. -/
theorem fieldLaw_eq_of_off_character (hc : U6_1c_removal)
    {U : Window} {A : Set ℂ} (hA : IsClosed A) (hthin : SmallCarpet U A)
    {μ ν : Measure (Fld U)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ h ∂μ, NegativeRegularity h)
    (hν : ∀ᵐ h ∂ν, NegativeRegularity h)
    (he : ∀ φ : Test U, Disjoint (tsupport (φ : ℂ → ℝ)) A →
      (∫ h, cis (h φ) ∂μ) = ∫ h, cis (h φ) ∂ν) : μ = ν := by
  let V : Window := ⟨points U \ A, U.isOpen.sdiff hA⟩
  have hVU : V ≤ U := sdiff_subset
  have hm : Measurable (restrictField (U := U) V) :=
    Lib.N2_3R.measurable_restrictField hVU
  have hmap : μ.map (restrictField V) = ν.map (restrictField V) := by
    apply InteractingSLE.RandomTest.ext_of_integral_cexp_rat
    intro s q
    have hchars : ∀ φ : Test V,
        (∫ h, cis (h φ) ∂μ.map (restrictField V)) =
          ∫ h, cis (h φ) ∂ν.map (restrictField V) := by
      intro φ
      have hcm : Measurable fun h : Fld V => cis (h φ) :=
        Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
      rw [integral_map hm.aemeasurable hcm.aestronglyMeasurable,
        integral_map hm.aemeasurable hcm.aestronglyMeasurable]
      simp only [Lib.N25_2.restrictField_eq hVU, InteractingSLE.GFF.restrictDist_apply]
      apply he
      rw [coe_testIncl hVU]
      exact disjoint_left.2 fun z hz hzA => (φ.tsupport_subset hz).2 hzA
    have hexp : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x :=
      fun x => by rw [Lib.N26_1Fin.cis_eq_exp, mul_comm]
    simp only [hexp]
    exact hchars _
  have : StandardBorelSpace (Fld U) := standardBorelSpace_distOn _
  have : StandardBorelSpace (Fld V) := standardBorelSpace_distOn _
  apply measure_eq_of_ae_injective hm hμ hν ?_ hmap
  intro h hh k hk heq
  apply hc U A hA hthin h k hh hk
  intro φ hφ
  let ψ : Test V := ⟨φ, φ.contDiff, φ.hasCompactSupport,
    fun z hz => ⟨φ.tsupport_subset hz, fun hzA => disjoint_left.1 hφ hz hzA⟩⟩
  have hp : testIncl V U ψ = φ := TestFunction.ext fun z => by
    rw [coe_testIncl hVU]; rfl
  have hpair := congrArg (fun T : Fld V => T ψ) heq
  simpa only [Lib.N25_2.restrictField_eq hVU,
    InteractingSLE.GFF.restrictDist_apply, hp] using hpair

/-- The local comparison follows from equality of the *joint* side
readout. Equality of the two separate marginal laws would not suffice. -/
theorem fieldLaw_eq_of_local_sides (hc : U6_1c_removal)
    {U : Window} {W : S10.Wall} (hW : W.Valid)
    (hthin : SmallCarpet U (pt ⁻¹' W.loop.trace))
    {μ ν : Measure (Fld U)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ h ∂μ, NegativeRegularity h)
    (hν : ∀ᵐ h ∂ν, NegativeRegularity h)
    (he : ∀ α β : Test U,
      tsupport (α : ℂ → ℝ) ⊆ points (sideWindow W .left) →
      tsupport (β : ℂ → ℝ) ⊆ points (sideWindow W .right) →
      (∫ h, cis (h α + h β) ∂μ) = ∫ h, cis (h α + h β) ∂ν) : μ = ν := by
  apply fieldLaw_eq_of_off_character hc
    ((P209.isClosed_trace W.loop).preimage OnePoint.continuous_coe) hthin hμ hν
  intro φ hφ
  have hts : tsupport (testIncl U ⊤ φ : ℂ → ℝ) ⊆
      (points U ∩ points (sideWindow W .left)) ∪
        (points U ∩ points (sideWindow W .right)) := by
    rw [coe_testIncl le_top, P209.points_sideWindow hW,
      P209.points_sideWindow hW]
    intro z hz
    have hoff : pt z ∉ W.loop.trace := disjoint_left.1 hφ hz
    rcases ((P209.wall_sides hW).union ▸ hoff : pt z ∈ W.left ∪ W.right) with hl | hr
    · exact Or.inl ⟨φ.tsupport_subset hz, hl⟩
    · exact Or.inr ⟨φ.tsupport_subset hz, hr⟩
  have hd : Disjoint (points (sideWindow W .left)) (points (sideWindow W .right)) := by
    rw [P209.points_sideWindow hW, P209.points_sideWindow hW]
    exact (P209.wall_sides hW).disj.preimage pt
  obtain ⟨α, β, hp, hα, hβ⟩ := Lib.N53_3Fin.cut_test
    (U.isOpen.inter (sideWindow W .left).isOpen)
    (U.isOpen.inter (sideWindow W .right).isOpen)
    (hd.mono inter_subset_right inter_subset_right) (testIncl U ⊤ φ) hts
  let α' : Test U := ⟨α, α.contDiff, α.hasCompactSupport, hα.trans inter_subset_left⟩
  let β' : Test U := ⟨β, β.contDiff, β.hasCompactSupport, hβ.trans inter_subset_left⟩
  have hsplit : φ = α' + β' := TestFunction.ext fun z => by
    have h := congrArg (fun ψ : PlaneTest => ψ z) hp
    change φ z = α z + β z
    change (testIncl U ⊤ φ) z = α z + β z at h
    simpa only [coe_testIncl le_top] using h
  simp only [hsplit, map_add]
  exact he α' β' (hα.trans inter_subset_right) (hβ.trans inter_subset_right)

end CriticalFK.P204
