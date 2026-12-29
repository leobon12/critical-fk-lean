import CriticalFK.P206CollarDecoder

/-! The two directions of the collar/remainder comparison. These Borel
readers persist under every absolutely continuous finite Palm window. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF

theorem projection_zero_on_collar {U V : Window} (P : AuxiliaryProjection U)
    (hVU : V ≤ outsideOpens U ⊤) :
    ∀ᵐ J ∂auxiliaryLaw, restrictField V (P.map J.rep) = 0 := by
  filter_upwards [P.zero] with J hJ
  apply restrictField_zero_of_larger hVU
  rwa [N25_2.restrictField_eq (show outsideOpens U ⊤ ≤ ⊤ from le_top)]

/-- Buffered collar data and the two shapes read the full real remainder
and the actual level. -/
theorem initial_remainder_from_collar (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    {U O O' V : Window} (hU : ZBAdmissible U) (P : AuxiliaryProjection U)
    {ε : ℝ} (hε : 0 < ε)
    (hbuffer : Metric.thickening ε (points U)ᶜ ⊆ points O)
    (hO' : (points O').Nonempty) (hO'O : O' ≤ O)
    (hO'U : Disjoint (points O') (closure (points U)))
    (hVU : V ≤ outsideOpens U ⊤)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    ∃ D : LocalAuxiliaryField O × (S10.Wall × ArcData) → PairRecord × PlaneField,
      Measurable D ∧
      ∀ᵐ x ∂(doubleLaw p q B).restrict {x | x.outer ∈ E ∧ x.observed ∈ F},
        D (localField O x.1, (x.outer, x.observed)) =
          (initialRecord x, x.lift - P.map x.1.rep) := by
  obtain ⟨A, hA, hAe⟩ := auxiliary_remainder_local_decoder hU hε hbuffer hO' hO'O
    hO'U P.map P.measurable P.noise P.zero P.independent P.harmonic
  obtain ⟨C, hC, hCe⟩ := initial_remainder_decoder hB hL p q B hball V E F hE hF
    hEV hFV P.map P.measurable P.shift (projection_zero_on_collar P hVU)
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  have hA' := ae_base_compProd ((loopIntensity p).prod (markedArcIntensity q B)) hAe
  refine ⟨fun y => C (A y.1, y.2),
    hC.comp ((hA.comp measurable_fst).prodMk measurable_snd), ?_⟩
  filter_upwards [ae_restrict_of_ae hA', hCe] with x hx hy
  change C (A (localField O x.1), (x.outer, x.observed)) = _
  rw [hx]
  exact hy

/-- Removing the interior noise leaves the exterior local quotient field
unchanged also in the real normalization at the outer wall. -/
theorem localField_from_real_remainder (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    {U V : Window} (P : AuxiliaryProjection U) (hVU : V ≤ outsideOpens U ⊤) :
    ∀ᵐ x ∂doubleLaw p q B,
      localField V (reduceField commonPeriod (x.lift - P.map x.1.rep)) =
        localField V x.1 := by
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  have hz := ae_base_compProd ((loopIntensity p).prod (markedArcIntensity q B))
    (projection_zero_on_collar P hVU)
  have hl := P205.outer_ae hB hL p q hball
    (P := fun y => IsRealLift y.1 (liftAtWall y.1 y.2))
    ((hB p).1.2.2.2.2.2.2.1.mono fun _ h => h.1)
  filter_upwards [hz, hl] with x hx hy
  have he := realLift_sub hy (P.map x.1.rep)
  change reduceField commonPeriod (x.lift - P.map x.1.rep) =
    reduceField commonPeriod (x.1.rep - P.map x.1.rep) at he
  rw [he]
  exact localField_remove_zero V x.1 (P.map x.1.rep) hx

end CriticalFK.P206
