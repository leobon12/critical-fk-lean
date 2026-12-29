import CriticalFK.P206PlaneProjection
import CriticalFK.S10DefsPalm
import LQGMetric.Field.RandomDistVersion

/-! P1180: the part of the field which is kept is a measurable function of the local field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric

namespace CriticalFK.P1180
open S10 P206

/-- A real reading of a completed observation is a measurable function of it, up to a null set. -/
theorem exists_factor {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω} {F : Ω → H}
    {Y : Ω → ℝ} (hY : Measurable[readSigma P F] Y) : ∃ g : H → ℝ, Measurable g ∧ ∀ᵐ x ∂P, Y x = g (F x) := by
  have h1 : ∀ q : ℚ, ∃ T : Set H, MeasurableSet T ∧ ∀ᵐ x ∂P, Y x < q ↔ F x ∈ T := by
    intro q
    obtain ⟨B, ⟨T, hT, hB⟩, h⟩ := Lib.N30_2ReadIndependence.known_of_readSigma (P := P) F
      (s := Y ⁻¹' Iio (q : ℝ)) (hY measurableSet_Iio)
    refine ⟨T, hT, ?_⟩
    subst hB
    filter_upwards [h] with x hx
    exact hx
  choose T hT h using h1
  let e : ℝ → ℚ → Prop := fun y q => y < q
  have he : MeasurableEmbedding e := by
    refine Measurable.measurableEmbedding (measurable_pi_iff.2 fun q => ?_) fun a b hab => ?_
    · exact measurableSet_setOfPred.1 (measurableSet_Iio (a := (q : ℝ)))
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
        have := congrFun hab q
        simp only [e, eq_iff_iff] at this
        exact absurd (this.1 h1) (not_lt.2 h2.le)
      · obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
        have := congrFun hab q
        simp only [e, eq_iff_iff] at this
        exact absurd (this.2 h1) (not_lt.2 h2.le)
  let c : H → ℚ → Prop := fun x q => x ∈ T q
  have hc : Measurable c := measurable_pi_iff.2 fun q => measurableSet_setOfPred.1 (hT q)
  refine ⟨Function.extend e id (fun _ => 0) ∘ c,
    (he.measurable_extend measurable_id measurable_const).comp hc, ?_⟩
  filter_upwards [ae_all_iff.2 h] with x hx
  have h2 : c (F x) = e (Y x) := funext fun q => propext (hx q).symm
  show Y x = Function.extend e id (fun _ => 0) (c (F x))
  rw [h2, he.injective.extend_apply]
  rfl

/-- The part which is kept. -/
def resid {V : Window} (P : AuxiliaryProjection V) (J : AuxiliaryField) : AuxiliaryField :=
  reduceField commonPeriod (J.rep - P.map J.rep)

/-- **The kept part is read from the local field.** -/
theorem exists_decoder {V U O : Window} (P : AuxiliaryProjection V) (hV : ZBAdmissible V) {ε : ℝ} (hε : 0 < ε)
    (hT : thickening ε (points V)ᶜ ⊆ points U) (hne : (points O).Nonempty) (hOU : O ≤ U)
    (hd : Disjoint (points O) (closure (points V))) :
    ∃ D : LocalAuxiliaryField U → AuxiliaryField, Measurable D ∧
      ∀ᵐ J ∂auxiliaryLaw, resid P J = D (localField U J) := by
  have : Fact (points U).Nonempty := ⟨hne.mono hOU⟩
  have hh := auxiliary_rep_law
  have he := hh.1.ae_eq_mk
  have hind : IndepFun (fun J : AuxiliaryField => P.map J.rep)
      (fun J => (Gauge.turns commonPeriod).pin (hh.1.mk (fun J : AuxiliaryField => J.rep) J - P.map J.rep))
      auxiliaryLaw := by
    have h := P.independent.comp measurable_id (Lib.N21_2Fin.measurable_rep commonPeriod_pos (V := ⊤))
    refine h.congr EventuallyEq.rfl ?_
    filter_upwards [he] with J hJ
    rw [← hJ]; rfl
  have hharm : ∀ᵐ J ∂auxiliaryLaw,
      HarmonicDist (hh.1.mk (fun J : AuxiliaryField => J.rep) J - P.map J.rep) (points V) := by
    filter_upwards [P.harmonic, he] with J h1 h2
    rwa [← h2]
  have key := Lib.N25_1.plane_markovCompl_measurable_of_thickening commonPeriod_pos hV hε hT hne hOU hd hh
    P.noise P.zero hind hharm
  have k2 : ∀ φ : PlaneTest, ∃ g : LocalAuxiliaryField U → ℝ, Measurable g ∧
      ∀ᵐ J ∂auxiliaryLaw, (resid P J).rep φ = g (localField U J) := by
    intro φ
    obtain ⟨Y, hY, h1⟩ := key φ
    obtain ⟨g, hg, h2⟩ := exists_factor hY
    refine ⟨fun x => g x.rep, hg.comp (Lib.N21_2Fin.measurable_rep commonPeriod_pos), ?_⟩
    filter_upwards [h1, h2, he] with J a b c
    refine Eq.trans ?_ ((a.trans b).trans ?_)
    · rw [← c]; rfl
    · rw [← c]; rfl
  choose g hg h using k2
  let D0 : LocalAuxiliaryField U → CoordJ → ℝ := fun x c => g (comb ⊤ c) x
  have hD0 : Measurable D0 := measurable_pi_iff.2 fun c => hg _
  refine ⟨fun x => reduceField commonPeriod (pairJInv ⊤ (D0 x)),
    (Lib.N21_2Fin.measurable_reduce commonPeriod).comp ((measurable_pairJInv ⊤).comp hD0), ?_⟩
  filter_upwards [ae_all_iff.2 fun c : CoordJ => h (comb ⊤ c)] with J hJ
  have h3 : D0 (localField U J) = pairJ ⊤ (resid P J).rep := funext fun c => (hJ c).symm
  show _ = reduceField commonPeriod (pairJInv ⊤ (D0 (localField U J)))
  rw [h3, pairJInv_pairJ]
  exact (Lib.N21_2.reduce_rep commonPeriod_pos _).symm

end CriticalFK.P1180
