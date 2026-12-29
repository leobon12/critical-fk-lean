import CriticalFK.P1307Slice
import CriticalFK.P1307Seen

/-! P1307: at one fixed outer wall, from countably many tests to all tests and all events. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal Distributions
namespace CriticalFK.P1307
open S10 P801 P202 P1171
open IGBlueprint.Root80_5 (block exists_block Disc)

variable {t : Side} {D : Window} {N : Marked → PlaneField}
  {G : S10.Wall × (PlaneTest → ℝ) → Fld D}

/-- All tests, for one event of the record. -/
theorem all_tests (hN : Measurable N) (hG : Measurable G) (hadm : ZBAdmissible D)
    {μ : Measure Marked} [IsProbabilityMeasure μ] {A : Set Marked}
    (hV : ∀ (l : List Disc) (hl : (block l : Set ℂ) ⊆ points D), ∀ p ∈ allT l,
      ∫ y in A, dif t D N G hl p y ∂μ = 0) {l : List Disc} (hl : (block l : Set ℂ) ⊆ points D)
    (p : BT l) : ∫ y in A, cis (N y (pl p)) ∂μ =
      ∫ y in A, charGaussian (mn t D N G y (inB hl p)) (greenCov (points D) (pl p) (pl p)) ∂μ := by
  obtain ⟨u, hu, ht⟩ := allT_dense p
  have h1 : ∫ y in A, dif t D N G hl p y ∂μ = 0 := by
    refine limit_zero (k := fun n => dif t D N G hl (u n)) (c := 2)
      (fun n => (measurable_dif t hN hG hl _).aestronglyMeasurable)
      (fun n => ae_of_all _ fun y => norm_diff _ _ _)
      (ae_of_all _ fun y => ?_) fun n => hV l hl (u n) (hu n)
    have a1 : Tendsto (fun n => N y (pl (u n))) atTop (𝓝 (N y (pl p))) :=
      ((map_continuous (N y)).tendsto _).comp ((continuous_pl.tendsto p).comp ht)
    have a2 : Tendsto (fun n => mn t D N G y (inB hl (u n))) atTop (𝓝 (mn t D N G y (inB hl p))) :=
      ((map_continuous (mn t D N G y)).tendsto _).comp (((continuous_inB hl).tendsto p).comp ht)
    exact tendsto_diff a1 a2 (((continuous_green hadm hl).tendsto p).comp ht)
      fun n => green_nonneg_pl hadm hl (u n)
  exact (split_int ((measurable_distOn_apply (pl p)).comp hN)
    ((measurable_distOn_apply (inB hl p)).comp (measurable_mn t hN hG)) measurable_const
    (ae_of_all _ fun _ => green_nonneg_pl hadm hl p)).1 h1

theorem fresh_at (hN : Measurable N) (hG : Measurable G) (hadm : ZBAdmissible D)
    {E : Marked → Window} {μ : Measure Marked} [IsProbabilityMeasure μ] {V : S10.Wall}
    (hVv : V.Valid) (hy1 : ∀ᵐ y ∂μ, y.2 = V) (hDU : closure (points D) ⊆ points (sideWindow V t))
    (hV : ∀ (l : List Disc) (hl : (block l : Set ℂ) ⊆ points D), ∀ p ∈ allT l,
      ∀ C, MeasurableSet C → ∫ y in crec D (sw t) N E ⁻¹' C, dif t D N G hl p y ∂μ = 0)
    {A : Set Marked}
    (hA : MeasurableSet[exteriorRecord (sideWindow V t) D
      (fun y => restrictField (sideWindow V t) (N y)) ⊔
        MeasurableSpace.generateFrom {below D E}] A) (φ : Test D) :
    (∫ y in A, cis (restrictField D (restrictField (sideWindow V t) (N y)) φ) ∂μ) =
      ∫ y in A, charGaussian (G (V, seen D (sideWindow V t) (N y)) φ)
        (greenCov (points D) φ φ) ∂μ := by
  have hsw := sw_eq hVv t
  obtain ⟨C, hC, rfl⟩ := crec_event hA
  have hset : crec D (fun _ => sideWindow V t) N E ⁻¹' C =ᵐ[μ] crec D (sw t) N E ⁻¹' C := by
    filter_upwards [hy1] with y hy
    have h1 : crec D (fun _ => sideWindow V t) N E y = crec D (sw t) N E y := by
      simp only [crec, hy, hsw]
    exact propext (Iff.of_eq (congrArg (· ∈ C) h1))
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset]
  obtain ⟨l, hl, hlD⟩ := exists_block D.isOpen φ.hasCompactSupport.isCompact φ.tsupport_subset
  let p₀ : BT l := mkT D φ hl
  have h2 := all_tests hN hG hadm (fun l hl p hp => hV l hl p hp C hC) hlD p₀
  have hφ : inB hlD p₀ = φ := by ext z; rfl
  have hDU' : D ≤ sideWindow V t := subset_closure.trans hDU
  let φ' : Test (sideWindow V t) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hDU'⟩
  refine Eq.trans ?_ (h2.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun y => congrArg cis ?_)
    exact (IGBlueprint.Lib.N27_4.restrictField_apply_of_coe hDU'
      (restrictField (sideWindow V t) (N y)) φ φ' fun _ => rfl).trans
      (restrict_eq (sideWindow V t) (N y) φ' (pl p₀) fun _ => rfl)
  · refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hy1] with y hy
    have h3 : mn t D N G y = G (V, seen D (sideWindow V t) (N y)) := by rw [mn, hy, hsw]
    rw [hφ, h3]
    rfl

end CriticalFK.P1307
