import CriticalFK.P206CollarRecords

/-! A real collar reading fixes the phase of a quotient Markov remainder.
This comparison needs no observation of a whole loop in a planar collar. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF

def anchoredRepresentative (φ : PlaneTest) (J : AuxiliaryField) (a : ℝ) : PlaneField :=
  shift J.rep (a - J.rep φ)

theorem measurable_anchoredRepresentative (φ : PlaneTest) :
    Measurable (fun y : AuxiliaryField × ℝ => anchoredRepresentative φ y.1 y.2) := by
  apply measurable_distOn_iff.mpr
  intro ψ
  simp only [anchoredRepresentative, N25_2Pin.shift_apply]
  have hrep := (N21_2Fin.measurable_rep commonPeriod_pos).comp
    (measurable_fst : Measurable (Prod.fst : AuxiliaryField × ℝ → AuxiliaryField))
  exact ((measurable_distOn_apply ψ).comp hrep).add
    ((measurable_snd.sub ((measurable_distOn_apply φ).comp hrep)).mul_const (mass ψ))

theorem anchoredRepresentative_eq {φ : PlaneTest} (hφ : mass φ = 1)
    {J : AuxiliaryField} {H : PlaneField} (hH : IsRealLift J H) :
    anchoredRepresentative φ J (H φ) = H := by
  obtain ⟨k, hk⟩ := P205.lift_eq hH
  rw [hk]
  unfold anchoredRepresentative
  rw [N25_2Pin.shift_apply, hφ, mul_one, add_sub_cancel_left]

theorem exists_collar_unit {O : Window} (hO : (points O).Nonempty) :
    ∃ φ : PlaneTest, mass φ = 1 ∧ tsupport φ ⊆ points O := by
  have he : (asTest ⊤ (unitTest O) : ℂ → ℝ) = unitTest O :=
    N2_3.coe_asTest _ ((unitTest O).tsupport_subset.trans le_top)
  refine ⟨asTest ⊤ (unitTest O), ?_, ?_⟩
  · unfold mass
    rw [he]
    exact N21_2Fin.mass_unitTest' hO
  · rw [he]
    exact (unitTest O).tsupport_subset

theorem noise_zero_pairing {U O : Window} (P : AuxiliaryProjection U)
    (hOU : O ≤ outsideOpens U ⊤) {φ : PlaneTest}
    (hφ : tsupport φ ⊆ points O) :
    ∀ᵐ J ∂auxiliaryLaw, P.map J.rep φ = 0 := by
  filter_upwards [projection_zero_on_collar P hOU] with J hJ
  have he := congrArg (fun T : Fld O => T (asTest O φ)) hJ
  rw [N2_3R.restrictField_apply le_top] at he
  have ht : asTest ⊤ (asTest O φ) = φ := by
    ext z
    rw [N2_3.coe_asTest _ ((asTest O φ).tsupport_subset.trans le_top),
      N2_3.coe_asTest _ hφ]
  rwa [ht] at he

/-- A buffered exterior of the smaller interior reads the real remainder
for the larger interior. A test outside both interiors fixes its real phase. -/
theorem real_remainder_decoder (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    {U V O O' : Window} (hV : ZBAdmissible V)
    (P : AuxiliaryProjection U) (Q : AuxiliaryProjection V)
    {ε : ℝ} (hε : 0 < ε)
    (hbuffer : Metric.thickening ε (points V)ᶜ ⊆ points O)
    (hO' : (points O').Nonempty) (hO'O : O' ≤ O)
    (hO'V : Disjoint (points O') (closure (points V)))
    (hOU : O ≤ outsideOpens U ⊤) :
    ∃ D : PlaneField → PlaneField, Measurable D ∧
      ∀ᵐ x ∂doubleLaw p q B,
        D (x.lift - P.map x.1.rep) = x.lift - Q.map x.1.rep := by
  obtain ⟨A, hA, hAe⟩ := auxiliary_remainder_local_decoder hV hε hbuffer
    hO' hO'O hO'V Q.map Q.measurable Q.noise Q.zero Q.independent Q.harmonic
  obtain ⟨φ, hφ, hφO'⟩ := exists_collar_unit hO'
  let D : PlaneField → PlaneField := fun T =>
    anchoredRepresentative φ (A (localField O (reduceField commonPeriod T))) (T φ)
  have hD : Measurable D := (measurable_anchoredRepresentative φ).comp
    ((hA.comp ((P200.Aux.measurable_part O).comp
      (N21_2Fin.measurable_reduce commonPeriod))).prodMk (measurable_distOn_apply φ))
  have hO'out : O' ≤ outsideOpens V ⊤ := by
    intro z hz
    exact ⟨Set.mem_univ _, fun hc => (Set.disjoint_left.mp hO'V) hz hc⟩
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.2.2.1.1
  have ha := ae_base_compProd ((loopIntensity p).prod (markedArcIntensity q B)) hAe
  have hp := ae_base_compProd ((loopIntensity p).prod (markedArcIntensity q B))
    (noise_zero_pairing P (hO'O.trans hOU) hφO')
  have hq := ae_base_compProd ((loopIntensity p).prod (markedArcIntensity q B))
    (noise_zero_pairing Q hO'out hφO')
  have hl := P205.outer_ae hB hL p q hball
    (P := fun y => IsRealLift y.1 (liftAtWall y.1 y.2))
    ((hB p).1.2.2.2.2.2.2.1.mono fun _ h => h.1)
  refine ⟨D, hD, ?_⟩
  filter_upwards [ha, hp, hq, hl,
    localField_from_real_remainder hB hL p q B hball P hOU] with x hx hxP hxQ hxL hxO
  change anchoredRepresentative φ
    (A (localField O (reduceField commonPeriod (x.lift - P.map x.1.rep))))
    ((x.lift - P.map x.1.rep) φ) = _
  rw [hxO, hx]
  have hread : (x.lift - P.map x.1.rep) φ = (x.lift - Q.map x.1.rep) φ := by
    change x.lift φ - P.map x.1.rep φ = x.lift φ - Q.map x.1.rep φ
    rw [hxP, hxQ]
  rw [hread]
  exact anchoredRepresentative_eq hφ (realLift_sub hxL (Q.map x.1.rep))

end CriticalFK.P206
